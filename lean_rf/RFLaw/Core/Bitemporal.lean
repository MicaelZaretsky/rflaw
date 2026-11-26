/-
  RFLaw.Core.Bitemporal — Двумерное битемпоральное ядро действия норм права РФ `(tFact, tEval)`:
  1. Улучшающие налоговые нормы с ограниченной обратной силой (п. 3–4 ст. 5 НК РФ) и
     запрет обратной силы ухудшающих налоговых законов (ст. 57 Конституции, п. 2 ст. 5 НК РФ).
  2. Смягчающие публично-деликтные нормы (ст. 54 Конституции, ст. 10 УК РФ, ст. 1.7 КоАП РФ).
  3. Постановления КС РФ в двух режимах (ст. 79 ФКЗ «О КС РФ»): утрата силы `exTunc` и
     отсроченная утрата силы `proFuturo` с окном без правового вакуума.
  4. Постановления Пленума ВС РФ с оговоркой об обратной силе или без неё
     (п. 5 ч. 3 ст. 311 АПК РФ, п. 5 ч. 4 ст. 392 ГПК РФ).
-/

import RFLaw.Core.Date
import RFLaw.Core.Temporal

namespace RFLaw.Core.Bitemporal
open RFLaw.Core.Date
open RFLaw.Core.Temporal

inductive RetroClause where
  | none
  | taxImprovingSince (since : ValidDate)
  | criminalMitigating
  deriving Repr, DecidableEq

inductive KsOverride where
  | exTunc (ksDate : ValidDate)
  | proFuturo (ksDate graceUntil : ValidDate)
  deriving Repr, DecidableEq

structure VsPlenumOverride where
  plenumDate           : ValidDate
  hasRetroReviewClause : Bool
  overridesAct         : Bool := true
  deriving Repr, DecidableEq

structure BitemporalAct where
  actMeta    : ActMetadata
  retro      : RetroClause := .none
  ksOverride : Option KsOverride := none
  vsOverride : Option VsPlenumOverride := none
  deriving Repr, DecidableEq

def notRepealedOn (a : ActMetadata) (d : ValidDate) : Bool :=
  match a.repealedDate with
  | none     => true
  | some rep => decide (d.toYMD < rep.toYMD)

def isKsBlocked (ba : BitemporalAct) (tEval : ValidDate) : Bool :=
  match ba.ksOverride with
  | none                    => false
  | some (.exTunc ksD)      => decide (ksD.toYMD ≤ tEval.toYMD)
  | some (.proFuturo _ grD) => decide (grD.toYMD ≤ tEval.toYMD)

def isVsBlocked (ba : BitemporalAct) (tFact tEval : ValidDate) : Bool :=
  match ba.vsOverride with
  | none    => false
  | some vs =>
      if vs.overridesAct && decide (vs.plenumDate.toYMD ≤ tEval.toYMD) then
        decide (vs.plenumDate.toYMD ≤ tFact.toYMD) || vs.hasRetroReviewClause
      else
        false

/-- Битемпоральный шлюз применимости нормы к юридическому факту от `tFact` при рассмотрении на `tEval`. -/
def isApplicableAt (ba : BitemporalAct) (tFact tEval : ValidDate) : Bool :=
  match effectiveFrom? ba.actMeta with
  | none => false
  | some eff =>
      if tEval.toYMD < eff.toYMD then
        false
      else if isKsBlocked ba tEval then
        false
      else if isVsBlocked ba tFact tEval then
        false
      else if isActEffectiveOn ba.actMeta tFact then
        true
      else
        match ba.retro with
        | .none => false
        | .taxImprovingSince since =>
            (ba.actMeta.regime == .taxImprovingRetro) &&
            decide (since.toYMD ≤ tFact.toYMD) &&
            decide (tFact.toYMD ≤ tEval.toYMD) &&
            notRepealedOn ba.actMeta tFact
        | .criminalMitigating =>
            (ba.actMeta.regime == .criminalMitigatingArt10) &&
            decide (tFact.toYMD ≤ tEval.toYMD) &&
            notRepealedOn ba.actMeta tEval

/-- Ст. 57 Конституции и п. 2 ст. 5 НК РФ: ухудшающая налоговая норма никогда не применяется ретроактивно. -/
theorem worseningTax_neverRetroactive
    (ba : BitemporalAct) (p : TaxPeriod) (tFact : ValidDate)
    (hReg : ba.actMeta.regime = .taxWorseningArt5 p)
    (hNotEff : isActEffectiveOn ba.actMeta tFact = false) :
    ∀ tEval : ValidDate, isApplicableAt ba tFact tEval = false := by
  intro tEval
  unfold isApplicableAt
  cases hEff : effectiveFrom? ba.actMeta with
  | none => rfl
  | some eff =>
      dsimp only
      by_cases hLt : tEval.toYMD < eff.toYMD
      · simp [hLt]
      · by_cases hK : isKsBlocked ba tEval = true
        · simp [hLt, hK]
        · by_cases hV : isVsBlocked ba tFact tEval = true
          · simp [hLt, hK, hV]
          · simp only [hLt, hK, hV, Bool.false_eq_true, ↓reduceIte, hNotEff]
            cases ba.retro with
            | none => rfl
            | taxImprovingSince _ =>
                have hNe : (ba.actMeta.regime == .taxImprovingRetro) = false := by rw [hReg]; rfl
                simp [hNe]
            | criminalMitigating =>
                have hNe : (ba.actMeta.regime == .criminalMitigatingArt10) = false := by rw [hReg]; rfl
                simp [hNe]

/-- Постановление КС РФ без отсрочки (`exTunc`) блокирует применение нормы с даты решения. -/
theorem ksExTunc_blocksAfterDecision
    (ba : BitemporalAct) (ksD tFact tEval : ValidDate)
    (hKs : ba.ksOverride = some (.exTunc ksD))
    (hAfter : ksD.toYMD ≤ tEval.toYMD) :
    isApplicableAt ba tFact tEval = false := by
  have hK : isKsBlocked ba tEval = true := by simp [isKsBlocked, hKs, hAfter]
  unfold isApplicableAt
  cases effectiveFrom? ba.actMeta with
  | none => rfl
  | some eff =>
      dsimp only
      by_cases hLt : tEval.toYMD < eff.toYMD
      · simp [hLt]
      · simp [hLt, hK]

/-- Постановление КС РФ с отсрочкой (`proFuturo`) блокирует норму строго после истечения срока отсрочки. -/
theorem ksProFuturo_blocksAfterGrace
    (ba : BitemporalAct) (ksD grace tFact tEval : ValidDate)
    (hKs : ba.ksOverride = some (.proFuturo ksD grace))
    (hAfter : grace.toYMD ≤ tEval.toYMD) :
    isApplicableAt ba tFact tEval = false := by
  have hK : isKsBlocked ba tEval = true := by simp [isKsBlocked, hKs, hAfter]
  unfold isApplicableAt
  cases effectiveFrom? ba.actMeta with
  | none => rfl
  | some eff =>
      dsimp only
      by_cases hLt : tEval.toYMD < eff.toYMD
      · simp [hLt]
      · simp [hLt, hK]

/-- В окне отсрочки (`proFuturo`) действующая норма сохраняет силу, исключая правовой вакуум. -/
theorem ksProFuturo_preservesDuringGrace
    (ba : BitemporalAct) (ksD grace eff tFact tEval : ValidDate)
    (hKs : ba.ksOverride = some (.proFuturo ksD grace))
    (hInGrace : tEval.toYMD < grace.toYMD)
    (hNoVs : ba.vsOverride = none)
    (hEff : effectiveFrom? ba.actMeta = some eff)
    (hAfterEff : eff.toYMD ≤ tEval.toYMD)
    (hFactEff : isActEffectiveOn ba.actMeta tFact = true) :
    isApplicableAt ba tFact tEval = true := by
  have hNotLt : ¬ (tEval.toYMD < eff.toYMD) := by omega
  have hNotGe : ¬ (grace.toYMD ≤ tEval.toYMD) := by omega
  have hK : isKsBlocked ba tEval = false := by simp [isKsBlocked, hKs, hNotGe]
  have hV : isVsBlocked ba tFact tEval = false := by simp [isVsBlocked, hNoVs]
  unfold isApplicableAt
  simp [hEff, hNotLt, hK, hV, hFactEff]

/-- П. 5 ч. 3 ст. 311 АПК РФ / п. 5 ч. 4 ст. 392 ГПК РФ: без оговорки об обратной силе ППВС не рушит прошлые факты. -/
theorem vsPlenum_noRetroWithoutClause
    (ba : BitemporalAct) (vs : VsPlenumOverride) (eff tFact tEval : ValidDate)
    (hNoKs : ba.ksOverride = none)
    (hVs : ba.vsOverride = some vs)
    (hNoRetro : vs.hasRetroReviewClause = false)
    (hBeforePlenum : tFact.toYMD < vs.plenumDate.toYMD)
    (hEff : effectiveFrom? ba.actMeta = some eff)
    (hAfterEff : eff.toYMD ≤ tEval.toYMD)
    (hFactEff : isActEffectiveOn ba.actMeta tFact = true) :
    isApplicableAt ba tFact tEval = true := by
  have hNotLt : ¬ (tEval.toYMD < eff.toYMD) := by omega
  have hNotGe : ¬ (vs.plenumDate.toYMD ≤ tFact.toYMD) := by omega
  have hK : isKsBlocked ba tEval = false := by simp [isKsBlocked, hNoKs]
  have hV : isVsBlocked ba tFact tEval = false := by
    unfold isVsBlocked
    simp only [hVs, hNoRetro]
    split <;> simp [hNotGe]
  unfold isApplicableAt
  simp [hEff, hNotLt, hK, hV, hFactEff]

/-- Консервативное расширение: на диагонали `tFact = tEval` без ретро-оговорок совпадает с одномерным шлюзом. -/
theorem bitemporal_diagonal_eq_unitemporal
    (ba : BitemporalAct) (d : ValidDate)
    (hNoRetro : ba.retro = .none)
    (hNoKs : ba.ksOverride = none)
    (hNoVs : ba.vsOverride = none) :
    isApplicableAt ba d d = isActEffectiveOn ba.actMeta d := by
  have hK : isKsBlocked ba d = false := by simp [isKsBlocked, hNoKs]
  have hV : isVsBlocked ba d d = false := by simp [isVsBlocked, hNoVs]
  unfold isApplicableAt isActEffectiveOn
  cases hEff : effectiveFrom? ba.actMeta with
  | none => rfl
  | some eff =>
      dsimp only
      by_cases hLt : d.toYMD < eff.toYMD
      · have hNotLe : ¬ (eff.toYMD ≤ d.toYMD) := by omega
        simp [hLt, hNotLe]
      · have hLe : eff.toYMD ≤ d.toYMD := by omega
        simp only [hLt, ↓reduceIte, hK, hV, Bool.false_eq_true, hNoRetro]
        cases hRep : ba.actMeta.repealedDate with
        | none => simp [hLe]
        | some rep =>
            by_cases hR : d.toYMD < rep.toYMD <;> simp [hLe, hR]

end RFLaw.Core.Bitemporal