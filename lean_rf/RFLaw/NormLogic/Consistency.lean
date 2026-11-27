/-
  RFLaw.NormLogic.Consistency — Доказательное ядро проверки непротиворечивости корпуса норм:
  1. Поиск реальных неустранённых коллизий `findConflictsAt` поверх `resolveConflictOnDate`
     с теоремами звучности (`conflictWitness_refutes_consistency`, `conflictWitness_has_active_pair`).
  2. Проверка временной синхронизированности бланкетных ссылок (`checkTemporalBlankets`)
     с теоремой `brokenTemporalBlanket_sound`.
  3. Точный антикоррупционный линтер ПП РФ № 96 v2 (`auditPP96v2`), устраняющий ложные
     срабатывания на материально-расчётных нормах (`substantiveCalc_noTermFalsePositive`).
-/

import RFLaw.NormLogic.Semantics

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket.Amendments

inductive ConflictKind where
  | deonticDeadlock
  | rateCollision
  | validityCollision
  | rightVsProhibition
  | priorityCycle
  deriving Repr, DecidableEq

def effectsConflict (e1 e2 : DeonticEffect) : Option ConflictKind :=
  match e1, e2 with
  | .obligatory a1 act1 _, .forbidden a2 act2 =>
      if a1 == a2 && act1 == act2 then some .deonticDeadlock else none
  | .forbidden a1 act1, .obligatory a2 act2 _ =>
      if a1 == a2 && act1 == act2 then some .deonticDeadlock else none
  | .citizenRight a1 act1, .forbidden a2 act2 =>
      if a1 == a2 && act1 == act2 then some .rightVsProhibition else none
  | .forbidden a1 act1, .citizenRight a2 act2 =>
      if a1 == a2 && act1 == act2 then some .rightVsProhibition else none
  | .officialPower a1 act1 _, .forbidden a2 act2 =>
      if a1 == a2 && act1 == act2 then some .deonticDeadlock else none
  | .forbidden a1 act1, .officialPower a2 act2 _ =>
      if a1 == a2 && act1 == act2 then some .deonticDeadlock else none
  | .taxRate id1 r1, .taxRate id2 r2 =>
      if id1 == id2 && r1 != r2 then some .rateCollision else none
  | .civilSanction d1 v1, .civilSanction d2 v2 =>
      if d1 == d2 && v1 != v2 then some .validityCollision else none
  | _, _ => none

private theorem beq_symm_bool {α : Type} [DecidableEq α] (x y : α) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; simp
  · have h1 : (x == y) = false := beq_false_of_ne h
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

private theorem bne_symm_bool {α : Type} [DecidableEq α] (x y : α) : (x != y) = (y != x) := by
  simp only [bne]
  rw [beq_symm_bool x y]

private theorem isSome_if_some {α : Type} (b : Bool) (x : α) :
    (if b then some x else none).isSome = b := by
  cases b <;> rfl

theorem effectsConflict_symm (e1 e2 : DeonticEffect) :
    (effectsConflict e1 e2).isSome = (effectsConflict e2 e1).isSome := by
  cases e1 <;> cases e2 <;> unfold effectsConflict <;> simp only [isSome_if_some] <;>
    first
    | rfl
    | exact congr (congrArg (· && ·) (beq_symm_bool _ _)) (beq_symm_bool _ _)
    | exact congr (congrArg (· && ·) (beq_symm_bool _ _)) (bne_symm_bool _ _)

def isTriggered (n : LegalNorm) (d : ValidDate) (env : FactEnv) : Bool :=
  match evalNorm n d env with
  | .triggered _ => true
  | _            => false

theorem isTriggered_implies_effective (n : LegalNorm) (d : ValidDate) (env : FactEnv)
    (hTrig : isTriggered n d env = true) :
    isActEffectiveOn n.actMeta d = true := by
  by_cases hEff : isActEffectiveOn n.actMeta d = true
  · exact hEff
  · have hFalse : isActEffectiveOn n.actMeta d = false := Bool.eq_false_iff.mpr hEff
    have hEval := evalNorm_inactive_notEffective n d env hFalse
    simp [isTriggered, hEval] at hTrig

def triggeredNorms (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) : List LegalNorm :=
  corpus.filter (fun n => isTriggered n d env)

def isDefeatedBy (d : ValidDate) (n other : LegalNorm) : Bool :=
  (effectsConflict n.effect other.effect).isSome &&
  (outcomeKind (resolveConflictOnDate d other.toConflictNorm n.toConflictNorm) == .kFirst)

def winningNorms (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) : List LegalNorm :=
  let trig := triggeredNorms corpus d env
  trig.filter (fun n => !(trig.any (fun other => isDefeatedBy d n other)))

structure VerifiedConflict where
  norm1Id : String
  norm2Id : String
  kind    : ConflictKind
  detail  : String
  deriving Repr, DecidableEq

def conflictDetail : ConflictKind → String
  | .deonticDeadlock    => "Несовместимые деонтические требования (обязанность/полномочие vs запрет)"
  | .rateCollision      => "Коллизия налоговых ставок по одному объекту"
  | .validityCollision  => "Противоречие о действительности/ничтожности/оспоримости сделки"
  | .rightVsProhibition => "Право гражданина заблокировано одновременным запретом"
  | .priorityCycle      => "Цикл попарных приоритетов (все сработавшие нормы преодолели друг друга)"

def checkPairConflict (n1 n2 : LegalNorm) : Option VerifiedConflict :=
  if decide (n1.normId < n2.normId) || (n1.normId == n2.normId) then
    match effectsConflict n1.effect n2.effect with
    | some k => some ⟨n1.normId, n2.normId, k, conflictDetail k⟩
    | none   => none
  else none

def findPairConflictsAt (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) :
    List VerifiedConflict :=
  let wins := winningNorms corpus d env
  wins.flatMap (fun n1 => wins.filterMap (fun n2 => checkPairConflict n1 n2))

def findPriorityCycleAt (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) :
    List VerifiedConflict :=
  let trig := triggeredNorms corpus d env
  let wins := winningNorms corpus d env
  match trig, wins with
  | n1 :: _, [] =>
      [⟨n1.normId, n1.normId, .priorityCycle, conflictDetail .priorityCycle⟩]
  | _, _ => []

def findConflictsAt (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv) :
    List VerifiedConflict :=
  findPairConflictsAt corpus d env ++ findPriorityCycleAt corpus d env

def CorpusConsistentOn (corpus : List LegalNorm) (d : ValidDate) : Prop :=
  ∀ env : FactEnv, findConflictsAt corpus d env = []

/-- Свидетель конфликта конструктивно опровергает непротиворечивость корпуса на дату `d`. -/
theorem conflictWitness_refutes_consistency
    (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv)
    (c : VerifiedConflict) (cs : List VerifiedConflict)
    (hFind : findConflictsAt corpus d env = c :: cs) :
    ¬ CorpusConsistentOn corpus d := by
  intro hCons
  have hEmpty := hCons env
  rw [hFind] at hEmpty
  contradiction

/-- Цикл приоритетов (все сработавшие нормы преодолели друг друга) опровергает непротиворечивость. -/
theorem priorityCycle_refutes_consistency
    (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv)
    (hTrig : (triggeredNorms corpus d env).isEmpty = false)
    (hWins : winningNorms corpus d env = []) :
    ¬ CorpusConsistentOn corpus d := by
  intro hCons
  have hEmpty := hCons env
  unfold findConflictsAt findPriorityCycleAt at hEmpty
  cases hT : triggeredNorms corpus d env with
  | nil => simp [hT] at hTrig
  | cons n1 _ =>
      simp only [hT, hWins, List.append_eq_nil_iff] at hEmpty
      exact List.noConfusion hEmpty.2

/-- Каждый найденный парный конфликт соответствует реальной активной неразрешённой паре норм корпуса. -/
theorem conflictWitness_has_active_pair
    (corpus : List LegalNorm) (d : ValidDate) (env : FactEnv)
    (c : VerifiedConflict)
    (hMem : c ∈ findConflictsAt corpus d env)
    (hNotCycle : c.kind ≠ .priorityCycle) :
    ∃ n1 n2,
      n1 ∈ corpus ∧ n2 ∈ corpus ∧
      n1.normId = c.norm1Id ∧ n2.normId = c.norm2Id ∧
      isActEffectiveOn n1.actMeta d = true ∧
      isActEffectiveOn n2.actMeta d = true ∧
      isTriggered n1 d env = true ∧
      isTriggered n2 d env = true ∧
      isDefeatedBy d n1 n2 = false ∧
      isDefeatedBy d n2 n1 = false ∧
      effectsConflict n1.effect n2.effect = some c.kind := by
  unfold findConflictsAt at hMem
  rw [List.mem_append] at hMem
  have hPairMem : c ∈ findPairConflictsAt corpus d env := by
    rcases hMem with hP | hC
    · exact hP
    · unfold findPriorityCycleAt at hC
      cases hT : triggeredNorms corpus d env <;> cases hW : winningNorms corpus d env <;> simp [hT, hW] at hC
      subst hC
      exact False.elim (hNotCycle rfl)
  unfold findPairConflictsAt at hPairMem
  rw [List.mem_flatMap] at hPairMem
  rcases hPairMem with ⟨n1, hn1Win, hc⟩
  rw [List.mem_filterMap] at hc
  rcases hc with ⟨n2, hn2Win, hCheck⟩
  unfold winningNorms at hn1Win hn2Win
  rw [List.mem_filter] at hn1Win hn2Win
  rcases hn1Win with ⟨hn1Trig, hn1NotDef⟩
  rcases hn2Win with ⟨hn2Trig, hn2NotDef⟩
  have hn1Trig' := hn1Trig
  have hn2Trig' := hn2Trig
  unfold triggeredNorms at hn1Trig hn2Trig
  rw [List.mem_filter] at hn1Trig hn2Trig
  rcases hn1Trig with ⟨hn1Corp, hIsTrig1⟩
  rcases hn2Trig with ⟨hn2Corp, hIsTrig2⟩
  have hNotDef12 : isDefeatedBy d n1 n2 = false := by
    cases hB : isDefeatedBy d n1 n2
    · rfl
    · have hAny : (triggeredNorms corpus d env).any (fun other => isDefeatedBy d n1 other) = true :=
        List.any_eq_true.mpr ⟨n2, hn2Trig', hB⟩
      simp [hAny] at hn1NotDef
  have hNotDef21 : isDefeatedBy d n2 n1 = false := by
    cases hB : isDefeatedBy d n2 n1
    · rfl
    · have hAny : (triggeredNorms corpus d env).any (fun other => isDefeatedBy d n2 other) = true :=
        List.any_eq_true.mpr ⟨n1, hn1Trig', hB⟩
      simp [hAny] at hn2NotDef
  unfold checkPairConflict at hCheck
  split at hCheck
  · cases hEff : effectsConflict n1.effect n2.effect with
    | none => simp [hEff] at hCheck
    | some k =>
        simp [hEff] at hCheck
        subst hCheck
        refine ⟨n1, n2, hn1Corp, hn2Corp, rfl, rfl, ?_, ?_, hIsTrig1, hIsTrig2, hNotDef12, hNotDef21, hEff⟩
        · exact isTriggered_implies_effective n1 d env hIsTrig1
        · exact isTriggered_implies_effective n2 d env hIsTrig2
  · simp at hCheck

structure BrokenTemporalLink where
  srcNormId : String
  tgtNormId : String
  reason    : String
  deriving Repr, DecidableEq

def checkOneBlanket (corpus : List LegalNorm) (d : ValidDate) (src : LegalNorm) (ref : NormRef) :
    Option BrokenTemporalLink :=
  if ref.astKind != .liveDisposition then
    none
  else
    match corpus.find? (fun tgt => tgt.normId == ref.targetNormId) with
    | none => some ⟨src.normId, ref.targetNormId, "Целевая норма отсутствует в корпусе"⟩
    | some tgt =>
        if !isActEffectiveOn tgt.actMeta d then
          some ⟨src.normId, ref.targetNormId, s!"Целевая норма не действует на дату {d}"⟩
        else none

def checkTemporalBlankets (corpus : List LegalNorm) (d : ValidDate) : List BrokenTemporalLink :=
  (corpus.filter (fun n => isActEffectiveOn n.actMeta d)).flatMap
    (fun src => src.references.filterMap (fun ref => checkOneBlanket corpus d src ref))

theorem brokenTemporalBlanket_sound
    (corpus : List LegalNorm) (d : ValidDate) (b : BrokenTemporalLink)
    (hMem : b ∈ checkTemporalBlankets corpus d) :
    ∃ src ∈ corpus,
      src.normId = b.srcNormId ∧
      isActEffectiveOn src.actMeta d = true ∧
      ∃ ref ∈ src.references,
        ref.astKind = .liveDisposition ∧
        ref.targetNormId = b.tgtNormId ∧
        (corpus.find? (fun tgt => tgt.normId == b.tgtNormId)).map
          (fun tgt => isActEffectiveOn tgt.actMeta d) ≠ some true := by
  unfold checkTemporalBlankets at hMem
  rw [List.mem_flatMap] at hMem
  rcases hMem with ⟨src, hSrcFilt, hRefMem⟩
  rw [List.mem_filter] at hSrcFilt
  rcases hSrcFilt with ⟨hSrcCorp, hSrcEff⟩
  rw [List.mem_filterMap] at hRefMem
  rcases hRefMem with ⟨ref, hRefIn, hOne⟩
  unfold checkOneBlanket at hOne
  by_cases hLive : ref.astKind = .liveDisposition
  · have hNe : (ref.astKind != .liveDisposition) = false := by simp [hLive]
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hOne
    cases hFind : corpus.find? (fun tgt => tgt.normId == ref.targetNormId) with
    | none =>
        simp [hFind] at hOne
        subst hOne
        refine ⟨src, hSrcCorp, rfl, hSrcEff, ref, hRefIn, hLive, rfl, ?_⟩
        simp [hFind]
    | some tgt =>
        simp [hFind] at hOne
        by_cases hTgtEff : isActEffectiveOn tgt.actMeta d = true
        · simp [hTgtEff] at hOne
        · have hTgtFalse : isActEffectiveOn tgt.actMeta d = false := Bool.eq_false_iff.mpr hTgtEff
          simp [hTgtFalse] at hOne
          subst hOne
          refine ⟨src, hSrcCorp, rfl, hSrcEff, ref, hRefIn, hLive, rfl, ?_⟩
          simp [hFind, hTgtFalse]
  · have hNe : (ref.astKind != .liveDisposition) = true := bne_iff_ne.mpr hLive
    simp [hNe] at hOne

/-- Коррупциогенные факторы по Методике ПП РФ от 26.02.2010 № 96 (ФЗ № 172-ФЗ). -/
inductive PP96Factor where
  | wideDiscretionNoTerm
  | competenceByVprave
  | openFoivBlanket
  | linguisticVagueness
  deriving Repr, DecidableEq

private def reduceConstBool : Formula → Option Bool
  | .tt => some true
  | .ff => some false
  | .not a => (reduceConstBool a).map (!·)
  | .and a b =>
      match reduceConstBool a, reduceConstBool b with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none
  | .or a b =>
      match reduceConstBool a, reduceConstBool b with
      | some true, _ | _, some true => some true
      | some false, some false => some false
      | _, _ => none
  | _ => none

private def formulaHasInt : Formula → Bool
  | .tt | .ff | .bVar _ | .hart _ _ => false
  | .intCmp _ _ _ => true
  | .not a => formulaHasInt a
  | .and a b | .or a b => formulaHasInt a || formulaHasInt b

private def formulaBVarsAux : Formula → List String
  | .bVar n => [n]
  | .not a => formulaBVarsAux a
  | .and a b | .or a b => formulaBVarsAux a ++ formulaBVarsAux b
  | _ => []

private def allBoolsHold (f : Formula) (bs : List (String × Bool)) : List String → Bool
  | [] => evalFormula (FactEnv.ofLists bs []) f == .isTrue
  | v :: rest => allBoolsHold f ((v, false) :: bs) rest && allBoolsHold f ((v, true) :: bs) rest

/-- Семантическая проверка тождественной истинности предпосылки (ловит `.tt`, `tt ∨ Q`,
    `¬ff`, а также булевы тавтологии вроде `P ∨ ¬P`). -/
def isFormulaAlwaysTrue (f : Formula) : Bool :=
  match reduceConstBool f with
  | some true => true
  | some false => false
  | none =>
      if !formulaHasInt f && !formulaHasHart f then
        let vs := (formulaBVarsAux f).foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []
        vs.length ≤ 5 && allBoolsHold f [] vs
      else false

/-- Точный антикоррупционный линтер v2: делит нормы на процедурные и материально-расчётные. -/
def auditPP96v2 (n : LegalNorm) : List PP96Factor :=
  let hasMissingTerm : Bool :=
    n.normClass == .procedural &&
      match n.effect with
      | .officialPower _ _ none   => true
      | .obligatory _ _ none      => true
      | _                         => false
  let fTerm : List PP96Factor :=
    if hasMissingTerm then [.wideDiscretionNoTerm] else []
  let fVprave : List PP96Factor :=
    match n.effect with
    | .officialPower _ _ _ =>
        if isFormulaAlwaysTrue n.premise || formulaHasHart n.premise then [.competenceByVprave] else []
    | _ => []
  let fBlanket : List PP96Factor :=
    if n.openFoivRef then [.openFoivBlanket] else []
  let fLing : List PP96Factor :=
    if normHasOpenTexture n then [.linguisticVagueness] else []
  fTerm ++ fVprave ++ fBlanket ++ fLing

theorem substantiveCalc_noTermFalsePositive (n : LegalNorm)
    (hCalc : n.normClass = .substantiveCalc) :
    PP96Factor.wideDiscretionNoTerm ∉ auditPP96v2 n := by
  have hNotProc : (n.normClass == .procedural) = false := by rw [hCalc]; rfl
  by_cases h1 : n.openFoivRef = true <;> by_cases h2 : normHasOpenTexture n = true <;>
    cases he : n.effect <;>
    simp [auditPP96v2, hNotProc, h1, h2, he] <;>
    try (split <;> simp)

theorem citizenRight_noDiscretionFlag (n : LegalNorm) (actor action : String)
    (hCit : n.effect = .citizenRight actor action) :
    PP96Factor.competenceByVprave ∉ auditPP96v2 n ∧
    PP96Factor.wideDiscretionNoTerm ∉ auditPP96v2 n := by
  by_cases h1 : n.openFoivRef = true <;> by_cases h2 : normHasOpenTexture n = true <;>
    simp [auditPP96v2, hCit, h1, h2]

end RFLaw.NormLogic
