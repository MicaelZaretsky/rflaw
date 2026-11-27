/-
  RFLaw.NormLogic.DSL — Человекочитаемый русский декларативный формат карточек `.rflaw`
  (взамен pipe-CSV v1), рекурсивный парсер булево-арифметических формул и деонтических
  последствий с компиляцией в `LegalNorm` (NormIR v2) и обратным принтером.
-/

import RFLaw.NormLogic.Consistency

namespace RFLaw.NormLogic.DSL
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket.Amendments
open RFLaw.NormLogic

private inductive FToken where
  | lparen
  | rparen
  | comma
  | andTok
  | orTok
  | notTok
  | trueTok
  | falseTok
  | hartTok
  | opTok (op : CmpOp)
  | intTok (v : Int)
  | strTok (s : String)
  | ident (s : String)
  deriving Repr, DecidableEq

private def isCyrillicChar (c : Char) : Bool :=
  (0x0400 ≤ c.toNat && c.toNat ≤ 0x052F)

private def isIdentChar (c : Char) : Bool :=
  c.isAlpha || isCyrillicChar c || c.isDigit || c == '_' || c == '.' || c == '-'

private def takeWhileChars (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
      if p c then
        let (hd, tl) := takeWhileChars p cs
        (c :: hd, tl)
      else ([], c :: cs)

private def parseDigitsNat (cs : List Char) : Option Nat :=
  (String.mk cs).toNat?

private def tokenizeLoop : Nat → List FToken → List Char → Except String (List FToken)
  | 0, _, _ => .error "Превышен лимит токенизации формулы"
  | _, acc, [] => .ok acc.reverse
  | fuel + 1, acc, c :: cs =>
      if c.isWhitespace then
        tokenizeLoop fuel acc cs
      else if c == '(' then
        tokenizeLoop fuel (.lparen :: acc) cs
      else if c == ')' then
        tokenizeLoop fuel (.rparen :: acc) cs
      else if c == ',' then
        tokenizeLoop fuel (.comma :: acc) cs
      else if c == '"' then
        let (inner, rest) := takeWhileChars (· != '"') cs
        match rest with
        | '"' :: tl => tokenizeLoop fuel (.strTok (String.mk inner) :: acc) tl
        | _ => .error "Незакрытая строковая кавычка в формуле"
      else if c == '<' then
        match cs with
        | '=' :: tl => tokenizeLoop fuel (.opTok .le :: acc) tl
        | _ => tokenizeLoop fuel (.opTok .lt :: acc) cs
      else if c == '>' then
        match cs with
        | '=' :: tl => tokenizeLoop fuel (.opTok .ge :: acc) tl
        | _ => tokenizeLoop fuel (.opTok .gt :: acc) cs
      else if c == '=' then
        tokenizeLoop fuel (.opTok .eq :: acc) cs
      else if c == '!' then
        match cs with
        | '=' :: tl => tokenizeLoop fuel (.opTok .ne :: acc) tl
        | _ => .error "Ожидалось '!=' после '!'"
      else if c == '-' then
        let (digs, tl) := takeWhileChars Char.isDigit cs
        match digs with
        | [] => .error "Неожиданный '-' вне отрицательного числа"
        | _ =>
            match parseDigitsNat digs with
            | some n => tokenizeLoop fuel (.intTok (-(n : Int)) :: acc) tl
            | none => .error "Некорректное целое число после '-'"
      else if c.isDigit then
        let (digs, tl) := takeWhileChars Char.isDigit (c :: cs)
        match parseDigitsNat digs with
        | some n => tokenizeLoop fuel (.intTok (n : Int) :: acc) tl
        | none => .error "Некорректное целое число"
      else if isIdentChar c then
        let (chars, tl) := takeWhileChars isIdentChar (c :: cs)
        let word := String.mk chars
        let tok :=
          if word == "И" || word == "AND" then .andTok
          else if word == "ИЛИ" || word == "OR" then .orTok
          else if word == "НЕ" || word == "NOT" then .notTok
          else if word == "ИСТИНА" || word == "TRUE" then .trueTok
          else if word == "ЛОЖЬ" || word == "FALSE" then .falseTok
          else if word == "ХАРТ" || word == "HART" then .hartTok
          else .ident word
        tokenizeLoop fuel (tok :: acc) tl
      else
        .error s!"Недопустимый символ в формуле: '{c}'"

mutual
  private def parseOr : Nat → List FToken → Except String (Formula × List FToken)
    | 0, _ => .error "Превышена глубина разбора формулы"
    | fuel + 1, toks => do
        let (lhs, rest) ← parseAnd fuel toks
        parseOrTail fuel lhs rest

  private def parseOrTail : Nat → Formula → List FToken → Except String (Formula × List FToken)
    | 0, lhs, toks => .ok (lhs, toks)
    | fuel + 1, lhs, .orTok :: rest => do
        let (rhs, rest2) ← parseAnd fuel rest
        parseOrTail fuel (.or lhs rhs) rest2
    | _, lhs, toks => .ok (lhs, toks)

  private def parseAnd : Nat → List FToken → Except String (Formula × List FToken)
    | 0, _ => .error "Превышена глубина разбора формулы"
    | fuel + 1, toks => do
        let (lhs, rest) ← parseUnary fuel toks
        parseAndTail fuel lhs rest

  private def parseAndTail : Nat → Formula → List FToken → Except String (Formula × List FToken)
    | 0, lhs, toks => .ok (lhs, toks)
    | fuel + 1, lhs, .andTok :: rest => do
        let (rhs, rest2) ← parseUnary fuel rest
        parseAndTail fuel (.and lhs rhs) rest2
    | _, lhs, toks => .ok (lhs, toks)

  private def parseUnary : Nat → List FToken → Except String (Formula × List FToken)
    | 0, _ => .error "Превышена глубина разбора формулы"
    | fuel + 1, .notTok :: rest => do
        let (inner, rest2) ← parseUnary fuel rest
        .ok (.not inner, rest2)
    | fuel + 1, toks => parseAtom fuel toks

  private def parseAtom : Nat → List FToken → Except String (Formula × List FToken)
    | 0, _ => .error "Превышена глубина разбора формулы"
    | fuel + 1, .lparen :: rest => do
        let (inner, rest2) ← parseOr fuel rest
        match rest2 with
        | .rparen :: tl => .ok (inner, tl)
        | _ => .error "Ожидалась закрывающая скобка ')'"
    | _, .trueTok :: rest => .ok (.tt, rest)
    | _, .falseTok :: rest => .ok (.ff, rest)
    | _, .hartTok :: .lparen :: .strTok crit :: .comma :: .strTok lawRef :: .rparen :: rest =>
        .ok (.hart crit lawRef, rest)
    | _, .ident v :: .opTok op :: .intTok rhs :: rest =>
        .ok (.intCmp v op rhs, rest)
    | _, .ident v :: rest =>
        .ok (.bVar v, rest)
    | _, tok :: _ => .error s!"Неожиданный токен в формуле: {repr tok}"
    | _, [] => .error "Пустая или незавершённая формула"
end

def parseFormula (src : String) : Except String Formula := do
  let cs := src.toList
  let toks ← tokenizeLoop (cs.length + 1) [] cs
  if toks.isEmpty then
    .error "Пустая формула"
  else
    let (f, rest) ← parseOr (toks.length + 8) toks
    match rest with
    | [] => .ok f
    | tok :: _ => .error s!"Лишние токены в конце формулы начиная с {repr tok}"

def printCmpOp : CmpOp → String
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "="
  | .ne => "!="

def printFormula : Formula → String
  | .tt              => "ИСТИНА"
  | .ff              => "ЛОЖЬ"
  | .bVar n          => n
  | .intCmp v op rhs => s!"{v} {printCmpOp op} {rhs}"
  | .hart c r        => s!"ХАРТ(\"{c}\", \"{r}\")"
  | .not f           => s!"(НЕ {printFormula f})"
  | .and f g         => s!"({printFormula f} И {printFormula g})"
  | .or f g          => s!"({printFormula f} ИЛИ {printFormula g})"

private def splitArgsTop (s : String) : List String :=
  (s.splitOn ",").map String.trim

private def parseOptTerm (s : String) : Except String (Option Nat) :=
  let t := s.trim
  if t == "НЕТ" || t == "НЕТ_СРОКА" then .ok none
  else
    match t.toNat? with
    | some n => .ok (some n)
    | none => .error s!"Некорректный срок в эффекте: {t}"

private def stripCall (prefixStr body : String) : Option String :=
  let t := body.trim
  if t.startsWith (prefixStr ++ "(") && t.endsWith ")" then
    let chars := t.toList.drop (prefixStr.length + 1)
    some (String.mk chars.dropLast)
  else none

def parseDealValidity (s : String) : Except String DealValidity :=
  let t := s.trim
  if t == "ДЕЙСТВИТЕЛЬНА" then .ok .valid
  else if t == "НИЧТОЖНА" then .ok .voidAbInitio
  else
    match stripCall "ОСПОРИМА" t with
    | some claimant => .ok (.voidable claimant.trim)
    | none => .error s!"Некорректный статус сделки: {t}"

def parseEffect (s : String) : Except String DeonticEffect := do
  let t := s.trim
  if let some inner := stripCall "ОБЯЗАН" t then
    match splitArgsTop inner with
    | [actor, action] => .ok (.obligatory actor action none)
    | [actor, action, termS] =>
        let term ← parseOptTerm termS
        .ok (.obligatory actor action term)
    | _ => .error s!"Ожидалось 2 или 3 аргумента в ОБЯЗАН(...): {t}"
  else if let some inner := stripCall "ЗАПРЕЩЕНО" t then
    match splitArgsTop inner with
    | [actor, action] => .ok (.forbidden actor action)
    | _ => .error s!"Ожидалось 2 аргумента в ЗАПРЕЩЕНО(...): {t}"
  else if let some inner := stripCall "ПРАВО" t then
    match splitArgsTop inner with
    | [actor, action] => .ok (.citizenRight actor action)
    | _ => .error s!"Ожидалось 2 аргумента в ПРАВО(...): {t}"
  else if let some inner := stripCall "ВПРАВЕ_ОРГАН" t then
    match splitArgsTop inner with
    | [actor, action] => .ok (.officialPower actor action none)
    | [actor, action, termS] =>
        let term ← parseOptTerm termS
        .ok (.officialPower actor action term)
    | _ => .error s!"Ожидалось 2 или 3 аргумента в ВПРАВЕ_ОРГАН(...): {t}"
  else if let some inner := stripCall "СТАВКА" t then
    match splitArgsTop inner with
    | [taxId, bpsS] =>
        match bpsS.toNat? with
        | some bps => .ok (.taxRate taxId bps)
        | none => .error s!"Ожидалось целое число б.п. в СТАВКА(...): {bpsS}"
    | _ => .error s!"Ожидалось 2 аргумента в СТАВКА(...): {t}"
  else if let some inner := stripCall "СДЕЛКА" t then
    let parts := splitArgsTop inner
    match parts with
    | [deal, valS] =>
        let v ← parseDealValidity valS
        .ok (.civilSanction deal v)
    | [deal, valPart1, valPart2] =>
        let v ← parseDealValidity (valPart1 ++ "," ++ valPart2)
        .ok (.civilSanction deal v)
    | _ => .error s!"Некорректный формат СДЕЛКА(...): {t}"
  else
    .error s!"Неизвестный тип последствия в ТО: {t}"

def printEffect : DeonticEffect → String
  | .obligatory a act none => s!"ОБЯЗАН({a}, {act})"
  | .obligatory a act (some d) => s!"ОБЯЗАН({a}, {act}, {d})"
  | .forbidden a act => s!"ЗАПРЕЩЕНО({a}, {act})"
  | .citizenRight a act => s!"ПРАВО({a}, {act})"
  | .officialPower a act none => s!"ВПРАВЕ_ОРГАН({a}, {act})"
  | .officialPower a act (some d) => s!"ВПРАВЕ_ОРГАН({a}, {act}, {d})"
  | .taxRate id bps => s!"СТАВКА({id}, {bps})"
  | .civilSanction d .valid => s!"СДЕЛКА({d}, ДЕЙСТВИТЕЛЬНА)"
  | .civilSanction d .voidAbInitio => s!"СДЕЛКА({d}, НИЧТОЖНА)"
  | .civilSanction d (.voidable cl) => s!"СДЕЛКА({d}, ОСПОРИМА({cl}))"

def parseKind : String → Except String NpaKind
  | "КОНСТИТУЦИЯ" => .ok .constitution
  | "КС" => .ok .ksAct
  | "ФКЗ" => .ok .fkz
  | "МЕЖД_ДОГОВОР" => .ok .internationalTreaty
  | "ФЗ" | "КОДЕКС" => .ok .fzOrCode
  | "УКАЗ" => .ok .presDecree
  | "ПП" => .ok .govDecree
  | "ФОИВ" => .ok .foivOrder
  | "СУБЪЕКТ" => .ok .subjectLaw
  | "МУНИЦИПАЛЬНЫЙ" => .ok .municipalAct
  | s => .error s!"Неизвестный ВИД акта: {s}"

def printKind : NpaKind → String
  | .constitution => "КОНСТИТУЦИЯ"
  | .ksAct => "КС"
  | .fkz => "ФКЗ"
  | .internationalTreaty => "МЕЖД_ДОГОВОР"
  | .fzOrCode => "ФЗ"
  | .presDecree => "УКАЗ"
  | .govDecree => "ПП"
  | .foivOrder => "ФОИВ"
  | .subjectLaw => "СУБЪЕКТ"
  | .municipalAct => "МУНИЦИПАЛЬНЫЙ"

def parseRegime : String → Except String EntryRegime
  | "ОБЩИЙ_5ФЗ" => .ok .generalFz5
  | "НАЛОГ_МЕСЯЦ" => .ok (.taxWorseningArt5 .month)
  | "НАЛОГ_КВАРТАЛ" => .ok (.taxWorseningArt5 .quarter)
  | "НАЛОГ_ГОД" => .ok (.taxWorseningArt5 .year)
  | "НАЛОГ_ЛЬГОТА" => .ok .taxImprovingRetro
  | "ОБЯЗ_247ФЗ" => .ok .mandatoryReq247
  | "УК_СМЯГЧ" => .ok .criminalMitigatingArt10
  | s => .error s!"Неизвестный РЕЖИМ: {s}"

def printRegime : EntryRegime → String
  | .generalFz5 => "ОБЩИЙ_5ФЗ"
  | .taxWorseningArt5 .month => "НАЛОГ_МЕСЯЦ"
  | .taxWorseningArt5 .quarter => "НАЛОГ_КВАРТАЛ"
  | .taxWorseningArt5 .year => "НАЛОГ_ГОД"
  | .taxImprovingRetro => "НАЛОГ_ЛЬГОТА"
  | .mandatoryReq247 => "ОБЯЗ_247ФЗ"
  | .criminalMitigatingArt10 => "УК_СМЯГЧ"

def parseScope : String → Except String JurisdictionScope
  | "ФЕДЕРАЛЬНОЕ" => .ok .federalArt71
  | "СОВМЕСТНОЕ" => .ok .jointArt72
  | "СУБЪЕКТ_ИСКЛ" => .ok .exclusiveSubjectArt73
  | s => .error s!"Неизвестное ВЕДЕНИЕ: {s}"

def printScope : JurisdictionScope → String
  | .federalArt71 => "ФЕДЕРАЛЬНОЕ"
  | .jointArt72 => "СОВМЕСТНОЕ"
  | .exclusiveSubjectArt73 => "СУБЪЕКТ_ИСКЛ"

def parseBranch : String → Except String LegalBranch
  | "НК_РФ" => .ok .nkRF
  | "ГК_РФ" => .ok .gkRF
  | "СК_РФ" => .ok .skRF
  | "КоАП_РФ" => .ok .koapRF
  | "УК_РФ" => .ok .ukRF
  | "ФЗ" => .ok .fzGeneral
  | "ФОИВ" => .ok .foivOrder
  | s => .error s!"Неизвестная ОТРАСЛЬ: {s}"

def printBranch : LegalBranch → String
  | .nkRF => "НК_РФ"
  | .gkRF => "ГК_РФ"
  | .skRF => "СК_РФ"
  | .koapRF => "КоАП_РФ"
  | .ukRF => "УК_РФ"
  | .fzGeneral => "ФЗ"
  | .foivOrder => "ФОИВ"

def parseNormClass : String → Except String NormClass
  | "ПРОЦЕДУРНАЯ" => .ok .procedural
  | "РАСЧЕТНАЯ" => .ok .substantiveCalc
  | "ОРГАНИЗАЦИОННАЯ" => .ok .organizational
  | s => .error s!"Неизвестный КЛАСС нормы: {s}"

def printNormClass : NormClass → String
  | .procedural => "ПРОЦЕДУРНАЯ"
  | .substantiveCalc => "РАСЧЕТНАЯ"
  | .organizational => "ОРГАНИЗАЦИОННАЯ"

private def parseOptDate (s : String) : Except String (Option ValidDate) :=
  let t := s.trim
  if t == "НЕТ" || t.isEmpty then .ok none
  else
    match ValidDate.parseIso? t with
    | some d => .ok (some d)
    | none => .error s!"Некорректная дата (ожидалось YYYY-MM-DD или НЕТ): {t}"

private def parseYesNo (s : String) : Except String Bool :=
  let t := s.trim
  if t == "ДА" || t == "1" then .ok true
  else if t == "НЕТ" || t == "0" || t.isEmpty then .ok false
  else .error s!"Ожидалось ДА или НЕТ, получено: {t}"

private def parseRefItem (s : String) : Except String NormRef := do
  let t := s.trim
  match t.splitOn "->" with
  | [kindS, tgt] =>
      let k := kindS.trim
      let ak ←
        if k == "ЖИВАЯ" then .ok AstNodeKind.liveDisposition
        else if k == "СНОСКА" || k == "ПРИМ" then .ok AstNodeKind.repealFootnote
        else if k == "ЗАГОЛОВОК" then .ok AstNodeKind.heading
        else .error s!"Неизвестный тип ссылки: {k}"
      .ok { targetNormId := tgt.trim, astKind := ak }
  | [tgt] => .ok { targetNormId := tgt, astKind := .liveDisposition }
  | _ => .error s!"Некорректный формат ссылки: {t}"

private def splitSemi (s : String) : List String :=
  let t := s.trim
  if t == "НЕТ" || t == "ПУСТО" || t.isEmpty then []
  else (t.splitOn ";").map String.trim |>.filter (fun x => !x.isEmpty)

private def parseKeyVal (ln : String) : Option (String × String) :=
  match ln.splitOn ":" with
  | [] | [_] => none
  | k :: rest => some (k.trim, (String.intercalate ":" rest).trim)

private def lookupField (kvs : List (String × String)) (k : String) : Option String :=
  (kvs.find? (fun p => p.1 == k)).map Prod.snd

def parseNormCard (cardText : String) : Except String LegalNorm := do
  let rawLines := cardText.splitOn "\n"
  let lines := rawLines.map String.trim |>.filter (fun l =>
    !l.isEmpty && !l.startsWith "#" && !l.startsWith "//" && !l.startsWith "--")
  if lines.isEmpty then
    .error "Пустая карточка нормы"
  let mut kvs : List (String × String) := []
  for ln in lines do
    match parseKeyVal ln with
    | some p => kvs := kvs ++ [p]
    | none => .error s!"Строка без 'КЛЮЧ: значение': {ln}"
  let normId ← match lookupField kvs "НОРМА" with
    | some v => if v.isEmpty then .error "Пустое поле НОРМА" else .ok v
    | none => .error "Отсутствует обязательное поле НОРМА"
  let actId := (lookupField kvs "АКТ").getD normId
  let kind ← parseKind ((lookupField kvs "ВИД").getD "ФЗ")
  let regime ← parseRegime ((lookupField kvs "РЕЖИМ").getD "ОБЩИЙ_5ФЗ")
  let pubDate ← parseOptDate ((lookupField kvs "ОПУБЛИКОВАН").getD "НЕТ")
  let adoptedDate ← match lookupField kvs "ПРИНЯТ" with
    | some adS =>
        match ValidDate.parseIso? adS with
        | some d => .ok d
        | none => .error s!"Некорректная дата ПРИНЯТ: {adS}"
    | none => .ok (pubDate.getD (ValidDate.mk! 2025 1 1))
  let declEff ← parseOptDate ((lookupField kvs "ВСТУПАЕТ").getD "НЕТ")
  let repealed ← parseOptDate ((lookupField kvs "УТРАТИЛ").getD "НЕТ")
  let eoOrder ← match lookupField kvs "ЕО" with
    | none => .ok 0
    | some s =>
        match s.toNat? with
        | some n => .ok n
        | none => .error s!"Некорректный номер ЕО: {s}"
  let minyust := match lookupField kvs "МИНЮСТ" with
    | none => none
    | some s => if s == "НЕТ" || s.isEmpty then none else some s
  let scope ← parseScope ((lookupField kvs "ВЕДЕНИЕ").getD "ФЕДЕРАЛЬНОЕ")
  let specIds := splitSemi ((lookupField kvs "СПЕЦ_НАД").getD "НЕТ")
  let branch ← parseBranch ((lookupField kvs "ОТРАСЛЬ").getD "НК_РФ")
  let normClass ← parseNormClass ((lookupField kvs "КЛАСС").getD "РАСЧЕТНАЯ")
  let defScope := (lookupField kvs "ОБЛАСТЬ").getD "общая"
  let premStr := (lookupField kvs "ЕСЛИ").getD "ИСТИНА"
  let premise ← parseFormula premStr
  let excItems := splitSemi ((lookupField kvs "КРОМЕ").getD "НЕТ")
  let exceptions ← excItems.mapM parseFormula
  let effStr ← match lookupField kvs "ТО" with
    | some v => .ok v
    | none => .error s!"Отсутствует обязательное поле ТО в норме {normId}"
  let effect ← parseEffect effStr
  let refItems := splitSemi ((lookupField kvs "ССЫЛКИ").getD "НЕТ")
  let references ← refItems.mapM parseRefItem
  let openFoiv ← parseYesNo ((lookupField kvs "ФОИВ_ОТКР").getD "НЕТ")
  let emerg247 ← parseYesNo ((lookupField kvs "ЧС_247").getD "НЕТ")
  let art79 ← parseYesNo ((lookupField kvs "БЛОК_СТ79").getD "НЕТ")
  let actMeta : ActMetadata := {
    actId := actId, kind := kind, regime := regime,
    adoptedDate := adoptedDate, publishedDate := pubDate,
    minyustRegNo := minyust, declaredEffective := declEff,
    repealedDate := repealed, eoOrder := eoOrder,
    emergencyEx247 := emerg247, blockedByKsArt79 := art79
  }
  .ok {
    normId := normId, actMeta := actMeta, scope := scope,
    specialOverIds := specIds, branch := branch, normClass := normClass,
    definitionScope := defScope, premise := premise, exceptions := exceptions,
    effect := effect, references := references, openFoivRef := openFoiv
  }

def splitCards (src : String) : List String :=
  let lines := src.splitOn "\n"
  let rec loop (cur : List String) (acc : List String) : List String → List String
    | [] =>
        let txt := String.intercalate "\n" cur.reverse
        if txt.trim.isEmpty then acc.reverse else (txt :: acc).reverse
    | ln :: rest =>
        if ln.trim == "---" then
          let txt := String.intercalate "\n" cur.reverse
          if txt.trim.isEmpty then loop [] acc rest
          else loop [] (txt :: acc) rest
        else
          loop (ln :: cur) acc rest
  loop [] [] lines

private def checkUniqueNormIds (seen : List String) : List LegalNorm → Except String Unit
  | [] => .ok ()
  | n :: rest =>
      if n.normId ∈ seen then
        .error s!"Дублирующийся идентификатор нормы в корпусе: {n.normId}"
      else
        checkUniqueNormIds (n.normId :: seen) rest

def parseCorpusDsl (src : String) : Except String (List LegalNorm) := do
  let cards := splitCards src
  let norms ← cards.mapM parseNormCard
  checkUniqueNormIds [] norms
  .ok norms

private def printOptDate : Option ValidDate → String
  | none => "НЕТ"
  | some d => toString d

private def printRef : NormRef → String
  | r =>
      let pfx := match r.astKind with
        | .liveDisposition => "ЖИВАЯ"
        | .repealFootnote => "СНОСКА"
        | .heading => "ЗАГОЛОВОК"
      s!"{pfx}->{r.targetNormId}"

def printNormCard (n : LegalNorm) : String :=
  let excs := if n.exceptions.isEmpty then "НЕТ"
    else String.intercalate "; " (n.exceptions.map printFormula)
  let refs := if n.references.isEmpty then "НЕТ"
    else String.intercalate "; " (n.references.map printRef)
  let specs := if n.specialOverIds.isEmpty then "НЕТ"
    else String.intercalate "; " n.specialOverIds
  let miny := n.actMeta.minyustRegNo.getD "НЕТ"
  String.intercalate "\n" [
    s!"НОРМА: {n.normId}",
    s!"АКТ: {n.actMeta.actId}",
    s!"ВИД: {printKind n.actMeta.kind}",
    s!"РЕЖИМ: {printRegime n.actMeta.regime}",
    s!"ПРИНЯТ: {n.actMeta.adoptedDate}",
    s!"ОПУБЛИКОВАН: {printOptDate n.actMeta.publishedDate}",
    s!"ВСТУПАЕТ: {printOptDate n.actMeta.declaredEffective}",
    s!"УТРАТИЛ: {printOptDate n.actMeta.repealedDate}",
    s!"ЕО: {n.actMeta.eoOrder}",
    s!"МИНЮСТ: {miny}",
    s!"ВЕДЕНИЕ: {printScope n.scope}",
    s!"СПЕЦ_НАД: {specs}",
    s!"ОТРАСЛЬ: {printBranch n.branch}",
    s!"КЛАСС: {printNormClass n.normClass}",
    s!"ОБЛАСТЬ: {n.definitionScope}",
    s!"ЕСЛИ: {printFormula n.premise}",
    s!"КРОМЕ: {excs}",
    s!"ТО: {printEffect n.effect}",
    s!"ССЫЛКИ: {refs}",
    s!"ФОИВ_ОТКР: {if n.openFoivRef then "ДА" else "НЕТ"}"
  ]

#guard (parseFormula "(режимУСН И доход <= 2000000000) И (НЕ подакциз)").isOk = true
#guard (parseFormula "ХАРТ(\"явная несоразмерность\", \"ст. 333 ГК\") ИЛИ долг > 0").isOk = true

end RFLaw.NormLogic.DSL
