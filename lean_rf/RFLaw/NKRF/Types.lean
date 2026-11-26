/-
  RFLaw.NKRF.Types — Базовые денежные типы, константы и точное округление налогов (ст. 52 п. 6 НК РФ),
  страховых взносов в копейках (п. 5 ст. 431 НК РФ) и расчётных ставок НДС (5/105, 7/107, 20/120, 22/122).
  Вся арифметика строго целочисленная (`Nat` / `Int`), без `Float` и без `Mathlib`.
-/

namespace RFLaw.NKRF

inductive TaxYear where
  | y2025
  | y2026
  deriving Repr, DecidableEq

abbrev Kopecks := Nat
abbrev Rubles := Nat
abbrev Bps := Nat

def roundRatArt52 (numKop denom : Nat) : Rubles :=
  if denom == 0 then 0 else (numKop + 50 * denom) / (100 * denom)

def taxByBps (baseKop : Kopecks) (rateBps : Bps) : Rubles :=
  (baseKop * rateBps + 500_000) / 1_000_000

def roundKopecksArt52 (kop : Kopecks) : Rubles :=
  (kop + 50) / 100

/-- Округление суммы до целых копеек при умножении на ставку в б.п. (п. 5 ст. 431 НК РФ). -/
def roundBpsToKop (baseKop : Kopecks) (rateBps : Bps) : Kopecks :=
  (baseKop * rateBps + 5000) / 10000

/-- Расчётная ставка НДС из цены с НДС (5/105, 7/107, 20/120, 22/122) в копейках. -/
def calcVatIncludedKop (grossKop : Kopecks) (rateBps : Bps) : Kopecks :=
  (grossKop * rateBps + (10_000 + rateBps) / 2) / (10_000 + rateBps)

theorem roundArt52_49Down (rub : Nat) :
    roundKopecksArt52 (rub * 100 + 49) = rub := by
  unfold roundKopecksArt52
  rw [show rub * 100 + 49 + 50 = 99 + 100 * rub by omega, Nat.add_mul_div_left 99 rub (by decide)]
  simp

theorem roundArt52_50Up (rub : Nat) :
    roundKopecksArt52 (rub * 100 + 50) = rub + 1 := by
  unfold roundKopecksArt52
  rw [show rub * 100 + 50 + 50 = 0 + 100 * (rub + 1) by omega, Nat.add_mul_div_left 0 (rub + 1) (by decide)]
  simp

theorem calcVatIncludedKop_le_gross (grossKop rateBps : Nat) :
    calcVatIncludedKop grossKop rateBps ≤ grossKop := by
  unfold calcVatIncludedKop
  have hPos : 0 < 10_000 + rateBps := by omega
  have hHalf : (10_000 + rateBps) / 2 < 10_000 + rateBps := by omega
  have hMul : grossKop * rateBps ≤ grossKop * (10_000 + rateBps) :=
    Nat.mul_le_mul_left grossKop (by omega : rateBps ≤ 10_000 + rateBps)
  have hBound : grossKop * rateBps + (10_000 + rateBps) / 2 < (grossKop + 1) * (10_000 + rateBps) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hDiv : (grossKop * rateBps + (10_000 + rateBps) / 2) / (10_000 + rateBps) < grossKop + 1 :=
    (Nat.div_lt_iff_lt_mul hPos).mpr hBound
  exact Nat.lt_succ_iff.mp hDiv

def steppedTaxMillions (incomeKop : Kopecks) :
    List (Kopecks × Bps) → Bps → Nat → Nat
  | [], topRateBps, prevCap =>
      if incomeKop > prevCap then (incomeKop - prevCap) * topRateBps else 0
  | (cap, rate) :: rest, topRateBps, prevCap =>
      if incomeKop ≤ prevCap then 0
      else
        let slice := min incomeKop cap - prevCap
        slice * rate + steppedTaxMillions incomeKop rest topRateBps cap

theorem steppedTax_zeroOnZero (steps : List (Kopecks × Bps)) (top : Bps) (p : Nat) :
    steppedTaxMillions 0 steps top p = 0 := by
  induction steps generalizing p with
  | nil => simp [steppedTaxMillions]
  | cons hd tl _ => simp [steppedTaxMillions]

theorem steppedTax_monotone_in_income (a b : Nat)
    (steps : List (Nat × Nat)) (top : Nat) (prev : Nat)
    (hLe : a ≤ b) :
    steppedTaxMillions a steps top prev ≤ steppedTaxMillions b steps top prev := by
  induction steps generalizing prev with
  | nil =>
      unfold steppedTaxMillions
      by_cases ha : a > prev
      · have hb : b > prev := by omega
        simp only [ha, hb, ↓reduceIte]
        exact Nat.mul_le_mul_right top (by omega : a - prev ≤ b - prev)
      · simp only [ha, ↓reduceIte]
        exact Nat.zero_le _
  | cons hd tl ih =>
      rcases hd with ⟨cap, rate⟩
      unfold steppedTaxMillions
      by_cases ha : a ≤ prev
      · simp only [ha, ↓reduceIte]
        exact Nat.zero_le _
      · have hb : ¬ (b ≤ prev) := by omega
        simp only [ha, hb, ↓reduceIte]
        have hSlice : min a cap - prev ≤ min b cap - prev := by omega
        have hHead : (min a cap - prev) * rate ≤ (min b cap - prev) * rate :=
          Nat.mul_le_mul_right rate hSlice
        have hTail := ih cap
        exact Nat.add_le_add hHead hTail

#guard roundKopecksArt52 49 = 0
#guard roundKopecksArt52 50 = 1
#guard calcVatIncludedKop 10_500_000 500 = 500_000
#guard calcVatIncludedKop 12_200_000 2200 = 2_200_000

end RFLaw.NKRF
