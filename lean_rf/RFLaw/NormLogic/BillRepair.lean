/-
  RFLaw.NormLogic.BillRepair — Доказательный PR-компилятор законопроектов и синтезатор
  минимальных правовых поправок:
  1. Пакеты законодательных изменений (`BillOp`, `applyBill`).
  2. Элементарные исправления (`RepairAction`: `СПЕЦ_НАД`, оговорка-исключение `КРОМЕ:`,
     синхронизация даты вступления бланкета, удаление недостижимой мёртвой нормы).
  3. Итеративный синтезатор `synthesizeRepairPlan` с доказанной теоремой
     `synthesizeRepairPlan_sound`: любая успешно сгенерированная поправка гарантированно
     обеспечивает полную непротиворечивость корпуса `CorpusConsistentOn` и целостность
     темпоральных бланкетных ссылок.
-/

import RFLaw.NormLogic.CompleteProver

namespace RFLaw.NormLogic
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket.Amendments

inductive BillOp where
  | addNorm (n : LegalNorm)
  | amendNorm (normId : String) (n : LegalNorm)
  | repealNorm (normId : String) (repealDate : ValidDate)
  deriving Repr, DecidableEq

def applyBillOp (corpus : List LegalNorm) : BillOp → List LegalNorm
  | .addNorm n => corpus ++ [n]
  | .amendNorm nid n => corpus.map (fun m => if m.normId == nid then n else m)
  | .repealNorm nid repD =>
      corpus.map (fun m =>
        if m.normId == nid then { m with actMeta := { m.actMeta with repealedDate := some repD } }
        else m)

def applyBill (base : List LegalNorm) (ops : List BillOp) : List LegalNorm :=
  ops.foldl applyBillOp base

inductive RepairAction where
  | addLexSpecialis (specialNormId generalNormId : String)
  | addCarveOutException (targetNormId : String) (guard : Formula)
  | alignEntryDate (normId : String) (newEff : ValidDate)
  | removeDeadNorm (normId : String)
  deriving Repr, DecidableEq

def applyRepairAction (corpus : List LegalNorm) : RepairAction → List LegalNorm
  | .addLexSpecialis specId genId =>
      corpus.map (fun n =>
        if n.normId == specId then
          let nextSpecs :=
            if genId ∈ n.specialOverIds then n.specialOverIds else n.specialOverIds ++ [genId]
          { n with specialOverIds := nextSpecs }
        else n)
  | .addCarveOutException targetId guard =>
      corpus.map (fun n =>
        if n.normId == targetId then { n with exceptions := n.exceptions ++ [guard] }
        else n)
  | .alignEntryDate nid newEff =>
      corpus.map (fun n =>
        if n.normId == nid then
          { n with actMeta := { n.actMeta with declaredEffective := some newEff } }
        else n)
  | .removeDeadNorm nid =>
      corpus.filter (fun n => n.normId != nid)

def applyRepairPlan (corpus : List LegalNorm) (plan : List RepairAction) : List LegalNorm :=
  plan.foldl applyRepairAction corpus

def isCleanCorpus (corpus : List LegalNorm) (d : ValidDate) : Bool :=
  isCorpusConsistentDec corpus d &&
  (checkTemporalBlankets corpus d).isEmpty &&
  (corpus.filter (fun n => isActEffectiveOn n.actMeta d && !normHasOpenTexture n && isNormDeadDec n d)).isEmpty

theorem carveOut_blocks_when_guard_true (n : LegalNorm) (guard : Formula)
    (d : ValidDate) (env : FactEnv)
    (hGuard : evalFormula env guard = .isTrue) :
    isTriggered { n with exceptions := n.exceptions ++ [guard] } d env = false := by
  have hMem : guard ∈ n.exceptions ++ [guard] :=
    List.mem_append.mpr (Or.inr List.mem_cons_self)
  unfold isTriggered evalNorm
  dsimp only
  cases hEff : isActEffectiveOn n.actMeta d with
  | false => rfl
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases evalFormula env n.premise with
      | isFalse => rfl
      | openHart _ => rfl
      | isTrue =>
          have hDisj := evalDisj_true_of_mem env (n.exceptions ++ [guard]) guard hMem hGuard
          simp [hDisj]

theorem isCleanCorpus_sound (corpus : List LegalNorm) (d : ValidDate)
    (hClean : isCleanCorpus corpus d = true) :
    CorpusConsistentOn corpus d ∧ checkTemporalBlankets corpus d = [] := by
  unfold isCleanCorpus at hClean
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hClean
  exact ⟨proveCorpusConsistent_sound corpus d hClean.1.1, hClean.1.2⟩

inductive RepairStrategyMode where
  | preferLexSpecialis
  | preferCarveOut
  deriving Repr, DecidableEq

private def chooseRoleOrder (n1 n2 : LegalNorm) : LegalNorm × LegalNorm :=
  let p1 := n1.normId.startsWith "Проект"
  let p2 := n2.normId.startsWith "Проект"
  if p2 && !p1 then (n2, n1)
  else if p1 && !p2 then (n1, n2)
  else
    match n1.effect, n2.effect with
    | .forbidden _ _, .obligatory _ _ _ => (n1, n2)
    | .forbidden _ _, .citizenRight _ _  => (n1, n2)
    | .obligatory _ _ _, .forbidden _ _  => (n2, n1)
    | .citizenRight _ _, .forbidden _ _  => (n2, n1)
    | _, _                               => (n2, n1)

private def canLexSpecialisResolve (special general : LegalNorm) : Bool :=
  let c1 := special.toConflictNorm
  let c2 := general.toConflictNorm
  effectiveRank c1 == effectiveRank c2 &&
  !(general.normId ∈ special.specialOverIds) &&
  !(special.normId ∈ general.specialOverIds)

private def nextRepairStep (mode : RepairStrategyMode) (corpus : List LegalNorm) (d : ValidDate) :
    Option RepairAction :=
  match corpus.find? (fun n => isActEffectiveOn n.actMeta d && !normHasOpenTexture n && isNormDeadDec n d) with
  | some deadN => some (.removeDeadNorm deadN.normId)
  | none =>
      match checkTemporalBlankets corpus d with
      | b :: _ =>
          match corpus.find? (fun tgt => tgt.normId == b.tgtNormId) with
          | none => none
          | some tgt =>
              match effectiveFrom? tgt.actMeta with
              | none => none
              | some tgtEff =>
                  match corpus.find? (fun src => src.normId == b.srcNormId) with
                  | none => none
                  | some src =>
                      match effectiveFrom? src.actMeta with
                      | some srcEff =>
                          if srcEff.toYMD < tgtEff.toYMD then
                            some (.alignEntryDate src.normId tgtEff)
                          else none
                      | none => none
      | [] =>
          match proveCorpusConsistent corpus d with
          | .consistent => none
          | .conflict _ c =>
              match corpus.find? (·.normId == c.norm1Id), corpus.find? (·.normId == c.norm2Id) with
              | some n1, some n2 =>
                  let (spec, gen) := chooseRoleOrder n1 n2
                  match mode with
                  | .preferLexSpecialis =>
                      if canLexSpecialisResolve spec gen then
                        some (.addLexSpecialis spec.normId gen.normId)
                      else if !formulaHasHart spec.premise then
                        some (.addCarveOutException gen.normId spec.premise)
                      else if !formulaHasHart gen.premise then
                        some (.addCarveOutException spec.normId gen.premise)
                      else none
                  | .preferCarveOut =>
                      if !formulaHasHart spec.premise then
                        some (.addCarveOutException gen.normId spec.premise)
                      else if !formulaHasHart gen.premise then
                        some (.addCarveOutException spec.normId gen.premise)
                      else if canLexSpecialisResolve spec gen then
                        some (.addLexSpecialis spec.normId gen.normId)
                      else none
              | _, _ => none

private def synthesizeLoop : Nat → RepairStrategyMode → List LegalNorm → ValidDate →
    List RepairAction → Option (List RepairAction × List LegalNorm)
  | 0, _, cur, d, acc =>
      if isCleanCorpus cur d then some (acc.reverse, cur) else none
  | fuel + 1, mode, cur, d, acc =>
      if isCleanCorpus cur d then
        some (acc.reverse, cur)
      else
        match nextRepairStep mode cur d with
        | none => none
        | some act =>
            let nextCur := applyRepairAction cur act
            synthesizeLoop fuel mode nextCur d (act :: acc)

/-- Автоматический синтез минимального плана правовых поправок с гарантией чистоты результата. -/
def synthesizeRepairPlan (mode : RepairStrategyMode) (corpus : List LegalNorm)
    (d : ValidDate) (fuel : Nat := 16) : Option (List RepairAction × List LegalNorm) :=
  synthesizeLoop fuel mode corpus d []

private theorem synthesizeLoop_clean (fuel : Nat) (mode : RepairStrategyMode)
    (cur : List LegalNorm) (d : ValidDate) (acc plan : List RepairAction)
    (rep : List LegalNorm)
    (hRes : synthesizeLoop fuel mode cur d acc = some (plan, rep)) :
    isCleanCorpus rep d = true := by
  induction fuel generalizing cur acc with
  | zero =>
      unfold synthesizeLoop at hRes
      by_cases hC : isCleanCorpus cur d = true
      · simp only [hC, ↓reduceIte, Option.some.injEq] at hRes
        injection hRes with _ hRep
        subst hRep
        exact hC
      · simp [hC] at hRes
  | succ k ih =>
      unfold synthesizeLoop at hRes
      by_cases hC : isCleanCorpus cur d = true
      · simp only [hC, ↓reduceIte, Option.some.injEq] at hRes
        injection hRes with _ hRep
        subst hRep
        exact hC
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hRes
        cases hStep : nextRepairStep mode cur d with
        | none => simp [hStep] at hRes
        | some act =>
            simp only [hStep] at hRes
            exact ih (applyRepairAction cur act) (act :: acc) hRes

/-- Главная теорема звучности синтезатора поправок: выдаваемый корпус математически непротиворечив. -/
theorem synthesizeRepairPlan_sound (mode : RepairStrategyMode) (corpus : List LegalNorm)
    (d : ValidDate) (fuel : Nat) (plan : List RepairAction) (rep : List LegalNorm)
    (hSynth : synthesizeRepairPlan mode corpus d fuel = some (plan, rep)) :
    CorpusConsistentOn rep d ∧ checkTemporalBlankets rep d = [] :=
  isCleanCorpus_sound rep d (synthesizeLoop_clean fuel mode corpus d [] plan rep hSynth)

end RFLaw.NormLogic