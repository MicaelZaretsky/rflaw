/-
  RFLaw.Semantic.LangLib — Контролируемый русский юридический язык (ЛГРЮЯ):
  - строгий грамматический синтаксис с обратимым парсером (`parseRuleLgr`) и печатью (`printRuleLgr`),
  - доказанная обратимость `parseLgr_printLgr` (`0 sorry`),
  - доказанные кислотные тесты неэквивалентности деонтики и условий.
-/

import RFLaw.Semantic.IR
import RFLaw.Semantic.Normalise

namespace RFLaw.Semantic.LangLib
open RFLaw.Semantic

def splitBy (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then [] :: splitBy sep cs
      else match splitBy sep cs with
        | [] => [[c]]
        | hd :: tl => (c :: hd) :: tl

def joinBy (sep : Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ [sep] ++ joinBy sep (y :: rest)

theorem splitBy_single (sep : Char) (x : List Char) (hNo : sep ∉ x) :
    splitBy sep x = [x] := by
  induction x with
  | nil => rfl
  | cons c cs ih =>
      have hc : c ≠ sep := fun h => hNo (by simp [h])
      have hcs : sep ∉ cs := fun h => hNo (by simp [h])
      have hNeq : (c == sep) = false := beq_false_of_ne hc
      simp [splitBy, hNeq, ih hcs]

theorem splitBy_cons_sep (sep : Char) (x rest : List Char) (hNo : sep ∉ x) :
    splitBy sep (x ++ sep :: rest) = x :: splitBy sep rest := by
  induction x with
  | nil => simp [splitBy]
  | cons c cs ih =>
      have hc : c ≠ sep := fun h => hNo (by simp [h])
      have hcs : sep ∉ cs := fun h => hNo (by simp [h])
      have hNeq : (c == sep) = false := beq_false_of_ne hc
      change splitBy sep (c :: (cs ++ sep :: rest)) = (c :: cs) :: splitBy sep rest
      simp [splitBy, hNeq, ih hcs]

theorem splitBy_joinBy (sep : Char) (parts : List (List Char))
    (hNonEmpty : parts ≠ []) (hClean : ∀ p ∈ parts, sep ∉ p) :
    splitBy sep (joinBy sep parts) = parts := by
  cases parts with
  | nil => contradiction
  | cons a tl =>
      induction tl generalizing a with
      | nil => exact splitBy_single sep a (hClean a (by simp))
      | cons b rest ih =>
          have ha : sep ∉ a := hClean a (by simp)
          have hSub : ∀ p ∈ (b :: rest), sep ∉ p := fun p hp => hClean p (by simp [hp])
          have hRec := ih b (by simp) hSub
          simp only [joinBy, List.append_assoc, List.singleton_append]
          rw [splitBy_cons_sep sep a (joinBy sep (b :: rest)) ha, hRec]

def printBranch : LegalBranch → String
  | .nkRF => "НК_РФ"
  | .gkRF => "ГК_РФ"
  | .skRF => "СК_РФ"
  | .koapRF => "КоАП_РФ"
  | .foivOrder => "ФОИВ"

def parseBranch : String → Option LegalBranch
  | "НК_РФ" => some .nkRF
  | "ГК_РФ" => some .gkRF
  | "СК_РФ" => some .skRF
  | "КоАП_РФ" => some .koapRF
  | "ФОИВ" => some .foivOrder
  | _ => none

def printDeontic : DeonticKind → String
  | .citizenRight => "ГРАЖДАНИН_ВПРАВЕ"
  | .officialDiscretionVprave => "ОРГАН_ВПРАВЕ"
  | .officialDuty => "ОРГАН_ОБЯЗАН"
  | .prohibited => "ЗАПРЕЩЕНО"

def parseDeontic : String → Option DeonticKind
  | "ГРАЖДАНИН_ВПРАВЕ" => some .citizenRight
  | "ОРГАН_ВПРАВЕ" => some .officialDiscretionVprave
  | "ОРГАН_ОБЯЗАН" => some .officialDuty
  | "ЗАПРЕЩЕНО" => some .prohibited
  | _ => none

def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def charToDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

def natToChars (n : Nat) : List Char :=
  if n < 10 then [digitToChar n]
  else natToChars (n / 10) ++ [digitToChar (n % 10)]
termination_by n
decreasing_by omega

def charsToNatAcc (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
      match charToDigit c with
      | some d => charsToNatAcc (acc * 10 + d) cs
      | none => none

def parseNatStrict (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => charsToNatAcc 0 cs

def printTerm : Option Nat → String
  | none => "НЕТ_СРОКА"
  | some n => String.mk (natToChars n)

def parseTerm (s : String) : Option (Option Nat) :=
  if s == "НЕТ_СРОКА" then some none
  else (parseNatStrict s).map some

def printCondChars : CondRF → List Char
  | .fact code desc => ['Ф', '~'] ++ code.toList ++ ['~'] ++ desc.toList
  | .hartBoundary name lawRef => ['Х', '~'] ++ name.toList ++ ['~'] ++ lawRef.toList
  | .not u => ['Н', 'Е', '~'] ++ printCondChars u

def printCond (u : CondRF) : String :=
  String.mk (printCondChars u)

def parseCondFields : List String → Option CondRF
  | ["Ф", code, desc] => some (.fact code desc)
  | ["Х", name, ref] => some (.hartBoundary name ref)
  | "НЕ" :: rest => (parseCondFields rest).map .not
  | _ => none

def parseCond (s : String) : Option CondRF :=
  parseCondFields ((splitBy '~' s.toList).map String.mk)

def printCondList : List CondRF → String
  | [] => "ПУСТО"
  | xs => String.mk (joinBy ';' (xs.map printCondChars))

def parseCondList (s : String) : Option (List CondRF) :=
  if s == "ПУСТО" then some []
  else ((splitBy ';' s.toList).map String.mk).mapM parseCond

def printRuleLgr (r : RuleIR) : String :=
  String.mk (joinBy '|' [
    r.ruleId.toList,
    (printBranch r.branch).toList,
    r.definitionScope.toList,
    r.subject.toList,
    (printDeontic r.deontic).toList,
    (printTerm r.termDays).toList,
    (printCondList r.conditions).toList,
    (printCondList r.exceptions).toList,
    r.result.toList,
    (if r.openFoivRef then "1" else "0").toList
  ])

inductive LgrError where
  | badSections (got : Nat)
  | badBranch (raw : String)
  | badDeontic (raw : String)
  | badTerm (raw : String)
  | badCondition (raw : String)
  | badException (raw : String)
  | badFoivFlag (raw : String)
  deriving Repr, DecidableEq

def parseRuleLgr (src : String) : Except LgrError RuleIR :=
  let secs := (splitBy '|' src.toList).map String.mk
  match secs with
  | [rid, brS, scS, subS, deoS, termS, condS, excS, resS, foivS] => do
      let br ← match parseBranch brS with
        | some v => .ok v | none => .error (.badBranch brS)
      let deo ← match parseDeontic deoS with
        | some v => .ok v | none => .error (.badDeontic deoS)
      let term ← match parseTerm termS with
        | some v => .ok v | none => .error (.badTerm termS)
      let cond ← match parseCondList condS with
        | some v => .ok v | none => .error (.badCondition condS)
      let exc ← match parseCondList excS with
        | some v => .ok v | none => .error (.badException excS)
      let foiv ← match foivS with
        | "1" => .ok true | "0" => .ok false | _ => .error (.badFoivFlag foivS)
      .ok {
        ruleId := rid, branch := br, definitionScope := scS, subject := subS,
        deontic := deo, termDays := term, conditions := cond, exceptions := exc,
        result := resS, openFoivRef := foiv
      }
  | xs => .error (.badSections xs.length)

def cleanString (s : String) : Prop :=
  '|' ∉ s.toList ∧ ';' ∉ s.toList ∧ '~' ∉ s.toList

def cleanCond : CondRF → Prop
  | .fact c d => cleanString c ∧ cleanString d ∧ c ≠ "НЕ"
  | .hartBoundary n r => cleanString n ∧ cleanString r ∧ n ≠ "НЕ"
  | .not u => cleanCond u

def cleanRuleForLgr (r : RuleIR) : Prop :=
  cleanString r.ruleId ∧ cleanString r.definitionScope ∧ cleanString r.subject ∧
  cleanString r.result ∧
  (∀ u ∈ r.conditions, cleanCond u) ∧
  (∀ u ∈ r.exceptions, cleanCond u)

private theorem toList_mk (xs : List Char) : (String.mk xs).toList = xs := rfl

private theorem mk_toList (s : String) : String.mk s.toList = s := by
  cases s; rfl

private theorem not_mem_of_append {α} [DecidableEq α] (c : α) (a b : List α)
    (ha : c ∉ a) (hb : c ∉ b) : c ∉ a ++ b := by
  intro h
  rcases List.mem_append.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem printCondChars_seps (u : CondRF) (hClean : cleanCond u) :
    '|' ∉ printCondChars u ∧ ';' ∉ printCondChars u := by
  induction u with
  | fact c d =>
      rcases hClean with ⟨hC, hD, _⟩
      unfold printCondChars
      simp [cleanString] at hC hD ⊢
      exact ⟨⟨hC.1, hD.1⟩, ⟨hC.2.1, hD.2.1⟩⟩
  | hartBoundary n r =>
      rcases hClean with ⟨hN, hR, _⟩
      unfold printCondChars
      simp [cleanString] at hN hR ⊢
      exact ⟨⟨hN.1, hR.1⟩, ⟨hN.2.1, hR.2.1⟩⟩
  | not u ih =>
      rcases ih hClean with ⟨h1, h2⟩
      unfold printCondChars
      simp [h1, h2]

private theorem printCondChars_hasTilde (u : CondRF) : '~' ∈ printCondChars u := by
  cases u with
  | fact _ _ => simp [printCondChars]
  | hartBoundary _ _ => simp [printCondChars]
  | not _ => simp [printCondChars]

private theorem parseCond_inverse (u : CondRF) (hClean : cleanCond u) :
    parseCond (printCond u) = some u := by
  unfold parseCond printCond
  rw [toList_mk]
  induction u with
  | fact c d =>
      rcases hClean with ⟨⟨_, _, hCt⟩, ⟨_, _, hDt⟩, _⟩
      have hL : printCondChars (.fact c d) =
          ['Ф'] ++ '~' :: (c.toList ++ '~' :: d.toList) := by
        unfold printCondChars; simp
      rw [hL, splitBy_cons_sep '~' _ _ (by decide),
          splitBy_cons_sep '~' _ _ hCt, splitBy_single '~' _ hDt]
      simp [parseCondFields]
  | hartBoundary n r =>
      rcases hClean with ⟨⟨_, _, hNt⟩, ⟨_, _, hRt⟩, _⟩
      have hL : printCondChars (.hartBoundary n r) =
          ['Х'] ++ '~' :: (n.toList ++ '~' :: r.toList) := by
        unfold printCondChars; simp
      rw [hL, splitBy_cons_sep '~' _ _ (by decide),
          splitBy_cons_sep '~' _ _ hNt, splitBy_single '~' _ hRt]
      simp [parseCondFields]
  | not u ih =>
      have hRec := ih hClean
      have hL : printCondChars (.not u) = ['Н', 'Е'] ++ '~' :: printCondChars u := rfl
      rw [hL, splitBy_cons_sep '~' _ _ (by decide)]
      change Option.map CondRF.not (parseCondFields (List.map String.mk (splitBy '~' (printCondChars u)))) = some (.not u)
      rw [hRec]
      rfl

private theorem printCondList_noBar (xs : List CondRF) (hClean : ∀ u ∈ xs, cleanCond u) :
    '|' ∉ (printCondList xs).toList := by
  cases xs with
  | nil => intro h; revert h; decide
  | cons hd tl =>
      unfold printCondList
      rw [toList_mk]
      have hAll : ∀ p ∈ ((hd :: tl).map printCondChars), '|' ∉ p := by
        intro p hp
        simp only [List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (printCondChars_seps u (hClean u hu)).1
      generalize (hd :: tl).map printCondChars = parts at hAll
      induction parts with
      | nil => simp [joinBy]
      | cons a rest ih =>
          cases rest with
          | nil => exact hAll a (by simp)
          | cons b rest2 =>
              have ha := hAll a (by simp)
              have hR := ih (fun p hp => hAll p (by simp [hp]))
              unfold joinBy
              apply not_mem_of_append
              · exact not_mem_of_append '|' a [';'] ha (by decide)
              · exact hR

private theorem charToDigit_digitToChar (d : Nat) (h : d < 10) :
    charToDigit (digitToChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

private theorem digitToChar_noBar (d : Nat) (h : d < 10) :
    '|' ≠ digitToChar d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem digitToChar_noCyrillicN (d : Nat) (h : d < 10) :
    'Н' ≠ digitToChar d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem natToChars_noBar (n : Nat) : '|' ∉ natToChars n := by
  unfold natToChars
  split
  · rename_i hn
    have hNe := digitToChar_noBar n hn
    simp [hNe]
  · apply not_mem_of_append
    · exact natToChars_noBar (n / 10)
    · have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hNe := digitToChar_noBar (n % 10) hm
      simp [hNe]
termination_by n
decreasing_by omega

private theorem natToChars_nonempty (n : Nat) : natToChars n ≠ [] := by
  unfold natToChars
  split <;> simp

private theorem charsToNatAcc_append (acc d : Nat) (hd : d < 10) (xs : List Char) :
    charsToNatAcc acc (xs ++ [digitToChar d]) =
      match charsToNatAcc acc xs with
      | some v => some (v * 10 + d)
      | none => none := by
  induction xs generalizing acc with
  | nil =>
      unfold charsToNatAcc
      simp [charToDigit_digitToChar d hd, charsToNatAcc]
  | cons c cs ih =>
      rw [List.cons_append]
      unfold charsToNatAcc
      cases charToDigit c with
      | none => simp
      | some a => simp; exact ih (acc * 10 + a)

private theorem charsToNatAcc_natToChars (n : Nat) :
    charsToNatAcc 0 (natToChars n) = some n := by
  unfold natToChars
  split
  · rename_i hn
    unfold charsToNatAcc
    simp [charToDigit_digitToChar n hn, charsToNatAcc]
  · rename_i hge
    have ihRec := charsToNatAcc_natToChars (n / 10)
    have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
    rw [charsToNatAcc_append 0 (n % 10) hm (natToChars (n / 10)), ihRec]
    dsimp only
    congr 1
    omega
termination_by n
decreasing_by omega

private theorem natToChars_noCyrillicN (n : Nat) : 'Н' ∉ natToChars n := by
  unfold natToChars
  split
  · rename_i hn
    have hNe := digitToChar_noCyrillicN n hn
    simp [hNe]
  · intro hBad
    rcases List.mem_append.mp hBad with h1 | h2
    · exact natToChars_noCyrillicN (n / 10) h1
    · have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hNe := digitToChar_noCyrillicN (n % 10) hm
      simp [hNe] at h2
termination_by n
decreasing_by omega

private theorem parseTerm_inverse (o : Option Nat) :
    parseTerm (printTerm o) = some o := by
  cases o with
  | none => simp [printTerm, parseTerm]
  | some n =>
      have hNe : printTerm (some n) ≠ "НЕТ_СРОКА" := by
        intro hEq
        have hBad : 'Н' ∈ natToChars n := by
          have hToL := congrArg String.toList hEq
          have h1 : natToChars n = "НЕТ_СРОКА".toList := by
            simpa [printTerm, toList_mk] using hToL
          rw [h1]; decide
        exact natToChars_noCyrillicN n hBad
      have hBeq : (printTerm (some n) == "НЕТ_СРОКА") = false := beq_false_of_ne hNe
      unfold parseTerm parseNatStrict printTerm at *
      rw [hBeq]
      simp only [Bool.false_eq_true, ↓reduceIte, toList_mk]
      cases hList : natToChars n with
      | nil => exact False.elim (natToChars_nonempty n hList)
      | cons c cs =>
          have hEq := charsToNatAcc_natToChars n
          rw [hList] at hEq
          simp [hEq]

private theorem printTerm_noBar (o : Option Nat) : '|' ∉ (printTerm o).toList := by
  cases o with
  | none => decide
  | some n =>
      unfold printTerm
      rw [toList_mk]
      exact natToChars_noBar n

private theorem mapM_map_some {α β} (g : α → β) (f : β → Option α) (xs : List α)
    (h : ∀ x ∈ xs, f (g x) = some x) :
    (xs.map g).mapM f = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : f (g x) = some x := h x (by simp)
      have hxs : (xs.map g).mapM f = some xs := ih (fun y hy => h y (by simp [hy]))
      simp [List.map_cons, List.mapM_cons, hx, hxs]

private theorem parseCondList_inverse (xs : List CondRF) (hClean : ∀ u ∈ xs, cleanCond u) :
    parseCondList (printCondList xs) = some xs := by
  cases xs with
  | nil => simp [printCondList, parseCondList]
  | cons hd tl =>
      have hNeEmpty : printCondList (hd :: tl) ≠ "ПУСТО" := by
        intro hEq
        have hTilde : '~' ∈ (printCondList (hd :: tl)).toList := by
          unfold printCondList
          cases tl with
          | nil =>
              simp [joinBy]
              exact printCondChars_hasTilde hd
          | cons b tl2 =>
              simp [joinBy]
              exact Or.inl (printCondChars_hasTilde hd)
        rw [hEq] at hTilde
        revert hTilde
        decide
      have hBeqFalse : (printCondList (hd :: tl) == "ПУСТО") = false := beq_false_of_ne hNeEmpty
      unfold parseCondList
      rw [hBeqFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hPartsClean : ∀ p ∈ ((hd :: tl).map printCondChars), ';' ∉ p := by
        intro p hp
        simp only [List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (printCondChars_seps u (hClean u hu)).2
      unfold printCondList
      rw [toList_mk, splitBy_joinBy ';' _ (by simp) hPartsClean, List.map_map]
      exact mapM_map_some printCond parseCond (hd :: tl) (fun u hu => parseCond_inverse u (hClean u hu))

/-- Главная теорема обратимости ЛГРЮЯ (`parse ∘ print = id`, 0 `sorry`). -/
theorem parseLgr_printLgr (r : RuleIR) (hClean : cleanRuleForLgr r) :
    parseRuleLgr (printRuleLgr r) = .ok r := by
  rcases hClean with ⟨hId, hSc, hSub, hRes, hCond, hExc⟩
  unfold parseRuleLgr printRuleLgr
  rw [toList_mk]
  have hNoBar : ∀ p ∈ [
      r.ruleId.toList, (printBranch r.branch).toList, r.definitionScope.toList,
      r.subject.toList, (printDeontic r.deontic).toList, (printTerm r.termDays).toList,
      (printCondList r.conditions).toList, (printCondList r.exceptions).toList,
      r.result.toList, (if r.openFoivRef then "1" else "0").toList
    ], '|' ∉ p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hId.1
    · cases r.branch <;> decide
    · exact hSc.1
    · exact hSub.1
    · cases r.deontic <;> decide
    · exact printTerm_noBar r.termDays
    · exact printCondList_noBar r.conditions hCond
    · exact printCondList_noBar r.exceptions hExc
    · exact hRes.1
    · cases r.openFoivRef <;> decide
  rw [splitBy_joinBy '|' _ (by simp) hNoBar]
  simp only [List.map_cons, List.map_nil, mk_toList]
  have hBr : parseBranch (printBranch r.branch) = some r.branch := by cases r.branch <;> rfl
  have hDeo : parseDeontic (printDeontic r.deontic) = some r.deontic := by cases r.deontic <;> rfl
  have hTerm := parseTerm_inverse r.termDays
  have hC := parseCondList_inverse r.conditions hCond
  have hE := parseCondList_inverse r.exceptions hExc
  cases r with
  | mk rid br sc sub deo term cond exc res foiv =>
      simp only [hBr, hDeo, hTerm, hC, hE] at *
      cases foiv <;> rfl

def exDiscretion : RuleIR :=
  { ruleId := "ФОИВ-1", branch := .foivOrder, definitionScope := "Регламент",
    subject := "Инспекция", deontic := .officialDiscretionVprave, termDays := none,
    conditions := [], result := "Отказать в выдаче" }

def exCitizenRight : RuleIR :=
  { exDiscretion with ruleId := "ГК-ст1", subject := "Гражданин", deontic := .citizenRight }

theorem exDiscretion_roundtrip : parseRuleLgr (printRuleLgr exDiscretion) = .ok exDiscretion := rfl
theorem exCitizen_roundtrip : parseRuleLgr (printRuleLgr exCitizenRight) = .ok exCitizenRight := rfl

theorem nonEquivDeonticLgr :
    printRuleLgr exDiscretion ≠ printRuleLgr exCitizenRight ∧
    printRuleLgr exDiscretion ≠ printRuleLgr { exDiscretion with deontic := .officialDuty } := by
  decide

theorem nonEquivSuffVsNec :
    let rIf : RuleIR := { exCitizenRight with deontic := .prohibited, conditions := [.fact "доход20М" "До 20М"] }
    let rOnlyIfNot : RuleIR := { exCitizenRight with deontic := .prohibited, conditions := [.not (.fact "доход20М" "До 20М")] }
    printRuleLgr rIf ≠ printRuleLgr rOnlyIfNot := by
  decide

end RFLaw.Semantic.LangLib
