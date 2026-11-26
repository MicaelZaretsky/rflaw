/-
  RFLaw.NKRF.Theorems — Универсальные параметрические теоремы налогового ядра v2:
  вместо единичных `#guard`/`decide`-заглушек здесь доказаны общие законы НК РФ
  для произвольных входных параметров (ограничение вычета взносов на УСН-6,
  непревышение льготного тарифа МСП над общим тарифом при любом ЕПВБ,
  ограниченность НДС в расчётной цене, блокировка 12-квартального гистерезиса).
-/

import RFLaw.NKRF.NDFL
import RFLaw.NKRF.USN_NDS

namespace RFLaw.NKRF.Theorems
open RFLaw.NKRF

theorem usn6_employer_deduction_capped_50pct (rawTax ins : Nat) :
    rawTax - rawTax / 2 ≤ applyUsn6Deduction true rawTax ins := by
  unfold applyUsn6Deduction
  simp only [↓reduceIte]
  have hMin : min ins (rawTax / 2) ≤ rawTax / 2 := Nat.min_le_right _ _
  omega

theorem usn6_soleProp_deduction_bounded (rawTax ins : Nat) :
    applyUsn6Deduction false rawTax ins ≤ rawTax := by
  unfold applyUsn6Deduction
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.sub_le _ _

/-- При любом размере зарплаты, накопленной базы, ЕПВБ и порога 1.5 МРОТ
    месячные взносы льготного МСП (ст. 427 НК РФ) никогда не превышают общий тариф 30%/15.1%. -/
theorem mspMonthMil_le_generalMonthMil (wage cumBefore epvb mrot15 : Nat) :
    mspMonthMil wage cumBefore epvb mrot15 ≤ generalMonthMil wage cumBefore epvb := by
  unfold mspMonthMil generalMonthMil
  dsimp only
  by_cases hCmp : min wage mrot15 ≤ min wage (epvb - min cumBefore epvb)
  · rw [Nat.min_eq_left hCmp]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem vatIncluded_netBase_le_gross (grossKop rateBps : Nat) :
    let vat := calcVatIncludedKop grossKop rateBps
    grossKop - vat ≤ grossKop ∧ (grossKop - vat) + vat = grossKop := by
  have hLe := calcVatIncludedKop_le_gross grossKop rateBps
  constructor
  · exact Nat.sub_le _ _
  · exact Nat.sub_add_cancel hLe

theorem hyst12Q_blocksUntil12AndOpensAfter (k : Nat) (hLt : k < 12) :
    let st : VatHystState := { reducedActive := true, quartersElapsed := k }
    (stepHystQuarter st true false).2 = .blockedByHyst12Q (12 - k) ∧
    (stepHystQuarter { st with quartersElapsed := 12 } true false).2 = .allowedStandardVat := by
  have hNotGe : ¬ (k ≥ 12) := by omega
  simp [stepHystQuarter, hNotGe]

end RFLaw.NKRF.Theorems
