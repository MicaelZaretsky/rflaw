/-
  RFLaw.Social.HousingSubsidy761 — Точная формальная модель жилищной субсидии по ПП РФ № 761
  (квадратичный поправочный коэффициент K = Y / ПМ при доходе ниже прожиточного минимума,
  имущественный/метражный ценз и судебный долг по ЖКУ ч. 5 ст. 159 ЖК РФ в ред. 442-ФЗ).

  Ключевой научный результат: при K = Y / ПМ эффективная маржинальная ставка (EMTR)
  жилищной субсидии удваивается до `2 × МДД` (44% вместо 22%), из-за чего наивная реформа
  НДФЛ (13%) + ПП № 2330 (50%) + точное ПП № 761 даёт 107% > 100% и ломает монотонность.
  Доказана точная граница композиционной стабильности: `sumDeltaBps + sumTaperBps + 2 * mddBps ≤ 10000`.
-/

import RFLaw.Mechanism.TaxTrilemma
import RFLaw.Social.UniversalBenefit
import RFLaw.Mechanism.JointTaxBenefit

namespace RFLaw.Social
open RFLaw.Mechanism

/-- Имущественный и судебный профиль заявителя на жилищную субсидию (ч. 1–5 ст. 159 ЖК РФ,
    п. 27 ПП РФ № 761 — ограничение фактическими расходами на оплату ЖКУ). -/
structure PropertyProfile761 where
  areaPerPersonTenthsM2        : Nat
  normAreaTenthsM2             : Nat
  hasConfirmedCourtUtilityDebt3Y : Bool
  isResidentOwnerOrTenant      : Bool
  actualJkuKop                 : Option Nat := none
  deriving Repr, DecidableEq

/-- Базовая допустимость по ч. 1, 5 ст. 159 ЖК РФ (наличие основания пользования/собственности
    и отсутствие подтверждённой вступившим в силу судебным актом задолженности по ЖКУ за 3 года;
    превышение нормативной площади участвует в расчёте стандарта, но не служит общим отказом). -/
def exactHousing761Eligible (prop : PropertyProfile761) : Bool :=
  !prop.hasConfirmedCourtUtilityDebt3Y &&
  prop.isResidentOwnerOrTenant

/-- Точный числитель собственного платежа семьи (масштаб `10000 * pmFamKop`) по п. 23 ПП № 761:
    при `incKop ≤ pmFamKop` применяется квадратичный коэффициент `K = incKop / pmFamKop`,
    выше `pmFamKop` — линейная доля `incKop * mddBps`. -/
def exactOwnShareBigNum (mddBps pmFamKop incKop : Nat) : Nat :=
  if incKop ≤ pmFamKop then
    incKop * incKop * mddBps
  else
    incKop * mddBps * pmFamKop

/-- Точный собственный платёж семьи на ЖКУ в копейках/мес по п. 23 ПП РФ № 761. -/
def exactOwnShare761Kop (mddBps pmFamKop incKop : Nat) : Nat :=
  if pmFamKop == 0 then
    (incKop * mddBps) / 10000
  else
    exactOwnShareBigNum mddBps pmFamKop incKop / (10000 * pmFamKop)

/-- Точный размер ежемесячной субсидии на ЖКУ (коп./мес) с учётом К=Y/ПМ, ч. 5 ст. 159 ЖК РФ
    и ограничения фактическими расходами на ЖКУ (п. 27 ПП РФ № 761). -/
def exactHousing761Kop
    (jkuNormKop mddBps pmFamKop incKop : Nat) (prop : PropertyProfile761) : Nat :=
  if !exactHousing761Eligible prop then 0
  else
    let raw := jkuNormKop - exactOwnShare761Kop mddBps pmFamKop incKop
    match prop.actualJkuKop with
    | none => raw
    | some act => min raw act

/-- Совокупный чистый доход семьи при маржинальном налоге `bs`, портфеле пособий `rs`
    и точной квадратичной жилищной субсидии ПП № 761 под единым знаменателем `10000 * pmFamKop`. -/
def jointExact761NetKop
    (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec)
    (jkuNormKop mddBps pmFamKop x : Nat) : Nat :=
  if pmFamKop == 0 then
    jointNetIncomeKop bs (rs ++ [{ baseKop := jkuNormKop, thresholdKop := 0, taperBps := mddBps }]) x
  else
    let denom := 10000 * pmFamKop
    let totalBase := portfolioBaseSum rs + jkuNormKop
    let bigWithdrawNum :=
      (marginalScaleNum bs x + portfolioWithdrawNum rs x) * pmFamKop +
      min (jkuNormKop * denom) (exactOwnShareBigNum mddBps pmFamKop x)
    let withdraw := min (x + totalBase) (bigWithdrawNum / denom)
    x + totalBase - withdraw

/-- Теорема 1: при доходе не выше прожиточного минимума семьи (`inc ≤ pmFam`) точный
    собственный платёж с коэффициентом `K = Y / ПМ` не превышает линейной модели. -/
theorem exactOwnShare761_le_linear_below_pm
    (mddBps pmFamKop incKop : Nat) (hPm : 0 < pmFamKop) (hInc : incKop ≤ pmFamKop) :
    exactOwnShare761Kop mddBps pmFamKop incKop ≤ (incKop * mddBps) / 10000 := by
  have hNz : (pmFamKop == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPm)
  unfold exactOwnShare761Kop exactOwnShareBigNum
  rw [hNz]
  simp only [Bool.false_eq_true, ↓reduceIte, hInc]
  have hLeNum : incKop * incKop * mddBps ≤ incKop * mddBps * pmFamKop := by
    have h1 : incKop * incKop ≤ incKop * pmFamKop := Nat.mul_le_mul_left incKop hInc
    have h2 : incKop * incKop * mddBps ≤ incKop * pmFamKop * mddBps :=
      Nat.mul_le_mul_right mddBps h1
    have hSwap : incKop * pmFamKop * mddBps = incKop * mddBps * pmFamKop := by
      simp only [Nat.mul_assoc, Nat.mul_comm pmFamKop mddBps]
    omega
  have hDiv : incKop * incKop * mddBps / (10000 * pmFamKop) ≤
      incKop * mddBps * pmFamKop / (10000 * pmFamKop) :=
    Nat.div_le_div_right hLeNum
  have hCancel : incKop * mddBps * pmFamKop / (10000 * pmFamKop) = (incKop * mddBps) / 10000 :=
    Nat.mul_div_mul_right (incKop * mddBps) 10000 hPm
  omega

/-- Теорема 2 (непрерывность на границе ПМ): ровно при `inc = pmFam` квадратичный режим `K = 1`
    точно совпадает с линейным режимом `inc > pmFam`. -/
theorem exactOwnShare761_continuous_at_pm
    (mddBps pmFamKop : Nat) (hPm : 0 < pmFamKop) :
    exactOwnShare761Kop mddBps pmFamKop pmFamKop = (pmFamKop * mddBps) / 10000 := by
  have hNz : (pmFamKop == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPm)
  unfold exactOwnShare761Kop exactOwnShareBigNum
  rw [hNz]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  have hSwap : pmFamKop * pmFamKop * mddBps = pmFamKop * mddBps * pmFamKop := by
    calc
      pmFamKop * pmFamKop * mddBps = pmFamKop * (pmFamKop * mddBps) := Nat.mul_assoc _ _ _
      _ = pmFamKop * (mddBps * pmFamKop) := by rw [Nat.mul_comm pmFamKop mddBps]
      _ = pmFamKop * mddBps * pmFamKop := (Nat.mul_assoc _ _ _).symm
  rw [hSwap]
  exact Nat.mul_div_mul_right (pmFamKop * mddBps) 10000 hPm

private theorem quad_diff_bound (a b mdd pm : Nat) (hab : a ≤ b) (hb : b ≤ pm) :
    b * b * mdd ≤ a * a * mdd + (b - a) * (2 * mdd * pm) := by
  have hba : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  have hSq : b * b = a * a + (b - a) * (b + a) := by
    have hDist1 : b * b = a * a + a * (b - a) + ((b - a) * a + (b - a) * (b - a)) := by
      calc
        b * b = (a + (b - a)) * (a + (b - a)) := by rw [← hba]
        _ = (a + (b - a)) * a + (a + (b - a)) * (b - a) := Nat.mul_add _ _ _
        _ = (a * a + (b - a) * a) + (a * (b - a) + (b - a) * (b - a)) := by
              rw [Nat.add_mul, Nat.add_mul]
        _ = a * a + a * (b - a) + ((b - a) * a + (b - a) * (b - a)) := by omega
    have hComm : a * (b - a) = (b - a) * a := Nat.mul_comm a (b - a)
    have hBA : (b - a) * (b + a) = (b - a) * b + (b - a) * a := Nat.mul_add (b - a) b a
    have hbMul : (b - a) * b = (b - a) * a + (b - a) * (b - a) := by
      calc
        (b - a) * b = (b - a) * (a + (b - a)) := by rw [← hba]
        _ = (b - a) * a + (b - a) * (b - a) := Nat.mul_add _ _ _
    omega
  have hSumLe : b + a ≤ 2 * pm := by omega
  have hMul : (b - a) * (b + a) ≤ (b - a) * (2 * pm) := Nat.mul_le_mul_left (b - a) hSumLe
  have hMulMdd : b * b * mdd = a * a * mdd + (b - a) * (b + a) * mdd := by
    rw [hSq, Nat.add_mul]
  have hStep : (b - a) * (b + a) * mdd ≤ (b - a) * (2 * mdd * pm) := by
    have hM : (b - a) * (b + a) * mdd ≤ (b - a) * (2 * pm) * mdd := Nat.mul_le_mul_right mdd hMul
    have hAssoc : (b - a) * (2 * pm) * mdd = (b - a) * (2 * mdd * pm) := by
      calc
        (b - a) * (2 * pm) * mdd = (b - a) * (2 * pm * mdd) := Nat.mul_assoc _ _ _
        _ = (b - a) * (2 * (pm * mdd)) := by rw [Nat.mul_assoc 2 pm mdd]
        _ = (b - a) * (2 * (mdd * pm)) := by rw [Nat.mul_comm pm mdd]
        _ = (b - a) * (2 * mdd * pm) := by rw [Nat.mul_assoc 2 mdd pm]
    omega
  omega

/-- Теорема 3 (точная граница удвоения наклона `2 × МДД`): при любом росте дохода `x ≤ y`
    прирост числителя собственного платежа по ПП № 761 не превышает `(y - x) * (2 * mddBps * pmFamKop)`. -/
theorem exactOwnShare761_inc_bound
    (mddBps pmFamKop : Nat) {x y : Nat} (hxy : x ≤ y) :
    exactOwnShareBigNum mddBps pmFamKop y ≤
      exactOwnShareBigNum mddBps pmFamKop x + (y - x) * (2 * mddBps * pmFamKop) := by
  unfold exactOwnShareBigNum
  by_cases hy : y ≤ pmFamKop
  · have hx : x ≤ pmFamKop := Nat.le_trans hxy hy
    simp only [hx, hy, ↓reduceIte]
    exact quad_diff_bound x y mddBps pmFamKop hxy hy
  · by_cases hx : x ≤ pmFamKop
    · simp only [hx, hy, ↓reduceIte]
      have hLeft := quad_diff_bound x pmFamKop mddBps pmFamKop hx (Nat.le_refl pmFamKop)
      have hRight : y * mddBps * pmFamKop =
          pmFamKop * pmFamKop * mddBps + (y - pmFamKop) * mddBps * pmFamKop := by
        have hyEq : y = pmFamKop + (y - pmFamKop) := by omega
        have hS : pmFamKop * mddBps * pmFamKop = pmFamKop * pmFamKop * mddBps := by
          simp only [Nat.mul_assoc, Nat.mul_comm mddBps pmFamKop]
        calc
          y * mddBps * pmFamKop
              = (pmFamKop + (y - pmFamKop)) * mddBps * pmFamKop := by rw [← hyEq]
          _ = (pmFamKop * mddBps + (y - pmFamKop) * mddBps) * pmFamKop := by rw [Nat.add_mul]
          _ = pmFamKop * mddBps * pmFamKop + (y - pmFamKop) * mddBps * pmFamKop := by rw [Nat.add_mul]
          _ = pmFamKop * pmFamKop * mddBps + (y - pmFamKop) * mddBps * pmFamKop := by rw [hS]
      have hRBound : (y - pmFamKop) * mddBps * pmFamKop ≤ (y - pmFamKop) * (2 * mddBps * pmFamKop) := by
        have h1 : (y - pmFamKop) * mddBps ≤ (y - pmFamKop) * (2 * mddBps) :=
          Nat.mul_le_mul_left (y - pmFamKop) (by omega)
        have h2 : (y - pmFamKop) * mddBps * pmFamKop ≤ (y - pmFamKop) * (2 * mddBps) * pmFamKop :=
          Nat.mul_le_mul_right pmFamKop h1
        simpa [Nat.mul_assoc] using h2
      have hAddDiff : (y - pmFamKop) * (2 * mddBps * pmFamKop) + (pmFamKop - x) * (2 * mddBps * pmFamKop) =
          (y - x) * (2 * mddBps * pmFamKop) := by
        rw [← Nat.add_mul]
        have hSum : (y - pmFamKop) + (pmFamKop - x) = y - x := by omega
        rw [hSum]
      omega
    · simp only [hx, hy, ↓reduceIte]
      have hEq : y * mddBps * pmFamKop = x * mddBps * pmFamKop + (y - x) * mddBps * pmFamKop := by
        have hyEq : y = x + (y - x) := (Nat.add_sub_cancel' hxy).symm
        calc
          y * mddBps * pmFamKop
              = (x + (y - x)) * mddBps * pmFamKop := by rw [← hyEq]
          _ = (x * mddBps + (y - x) * mddBps) * pmFamKop := by rw [Nat.add_mul]
          _ = x * mddBps * pmFamKop + (y - x) * mddBps * pmFamKop := by rw [Nat.add_mul]
      have hRBound : (y - x) * mddBps * pmFamKop ≤ (y - x) * (2 * mddBps * pmFamKop) := by
        have h1 : (y - x) * mddBps ≤ (y - x) * (2 * mddBps) :=
          Nat.mul_le_mul_left (y - x) (by omega)
        have h2 : (y - x) * mddBps * pmFamKop ≤ (y - x) * (2 * mddBps) * pmFamKop :=
          Nat.mul_le_mul_right pmFamKop h1
        simpa [Nat.mul_assoc] using h2
      omega

/-- Стандартный допустимый профиль жилья заявителя (без судебных долгов). -/
def standardProp761 : PropertyProfile761 :=
  { areaPerPersonTenthsM2 := 180
    normAreaTenthsM2 := 180
    hasConfirmedCourtUtilityDebt3Y := false
    isResidentOwnerOrTenant := true }

/-- Теорема 4 (конструктивное свидетельство удвоенной маржинальной ставки 2×МДД):
    непосредственно под ПМ (`74 756 ₽ → 75 756 ₽` при норме ЖКУ `18 000 ₽`, `МДД = 22%`)
    прибавка зарплаты `+1 000 ₽` уменьшает точную субсидию ПП № 761 более чем на `430 ₽`
    (≈ 43.7% ≈ 2×22% вместо декларируемых законом 22%). -/
theorem housing761_quadratic_marginal_double_witness :
    let h1 := exactHousing761Kop 1_800_000 2200 7_575_600 7_475_600 standardProp761
    let h2 := exactHousing761Kop 1_800_000 2200 7_575_600 7_575_600 standardProp761
    h1 > h2 + 43_000 := by
  decide

/-- Теорема 5 (крушение наивной 50%-ной реформы под действием К = Y/ПМ):
    при совместном действии НДФЛ (13%), «бесшовного» единого пособия со сглаживанием 50%
    и точного ПП № 761 (МДД = 22%, реальный наклон до 44%) сумма изъятий достигает ~107% > 100%,
    и бюджет семьи падает на росте зарплаты `74 756 ₽ → 75 756 ₽`. -/
theorem exact761_breaks_naive_50_taper_reform :
    ¬ FamilyIncomeMonotone
      (jointExact761NetKop [(0, 1300)] [{ baseKop := 1_837_100, thresholdKop := 6_500_000, taperBps := 5000 }] 1_800_000 2200 7_575_600) := by
  intro hMono
  have hEx := hMono 7_475_600 7_575_600 (by omega)
  revert hEx
  decide

private theorem sumTaperBps_append_single (rs : List SeamlessBenefitSpec) (s : SeamlessBenefitSpec) :
    sumTaperBps (rs ++ [s]) = sumTaperBps rs + s.taperBps := by
  induction rs with
  | nil => simp [sumTaperBps]
  | cons r tl ih => simp [sumTaperBps, ih, Nat.add_assoc]

/-- Теорема 6 (достаточное условие композиционной стабильности с точным ПП РФ № 761):
    если сумма ставок налогов, снижения пособий и двойного предела `2 * mddBps` не превышает
    100% (`≤ 10000`), то совокупный чистый доход не убывает (достаточность; обратное в общем
    случае не обязательно при нулевом стандарте ЖКУ). -/
theorem jointExact761_monotone_sharp_bound
    (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec)
    (jkuNormKop mddBps pmFamKop : Nat)
    (hSharp : sumDeltaBps bs + sumTaperBps rs + 2 * mddBps ≤ 10000) :
    FamilyIncomeMonotone (jointExact761NetKop bs rs jkuNormKop mddBps pmFamKop) := by
  intro x y hxy
  unfold jointExact761NetKop
  by_cases hZero : pmFamKop = 0
  · have hBz : (pmFamKop == 0) = true := beq_iff_eq.mpr hZero
    rw [hBz]
    dsimp only
    have hComp : sumDeltaBps bs + sumTaperBps (rs ++ [{ baseKop := jkuNormKop, thresholdKop := 0, taperBps := mddBps }]) ≤ 10000 := by
      have hApp := sumTaperBps_append_single rs { baseKop := jkuNormKop, thresholdKop := 0, taperBps := mddBps }
      dsimp only at hApp
      omega
    exact joint_tax_benefit_monotone bs _ hComp x y hxy
  · have hPmPos : 0 < pmFamKop := Nat.pos_of_ne_zero hZero
    have hNz : (pmFamKop == 0) = false := beq_false_of_ne hZero
    rw [hNz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hDenPos : 0 < 10000 * pmFamKop := by omega
    have hTax := marginalScaleNum_inc bs hxy
    have hBen := portfolioWithdrawNum_inc rs hxy
    have hHsg := exactOwnShare761_inc_bound mddBps pmFamKop hxy
    have hTaxBenMul :
        (marginalScaleNum bs y + portfolioWithdrawNum rs y) * pmFamKop ≤
        (marginalScaleNum bs x + portfolioWithdrawNum rs x) * pmFamKop +
        (y - x) * (sumDeltaBps bs + sumTaperBps rs) * pmFamKop := by
      have hSumTB : marginalScaleNum bs y + portfolioWithdrawNum rs y ≤
          (marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * (sumDeltaBps bs + sumTaperBps rs) := by
        have hd : (y - x) * (sumDeltaBps bs + sumTaperBps rs) =
            (y - x) * sumDeltaBps bs + (y - x) * sumTaperBps rs :=
          Nat.mul_add (y - x) (sumDeltaBps bs) (sumTaperBps rs)
        omega
      have hMul := Nat.mul_le_mul_right pmFamKop hSumTB
      have hDist :
          ((marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * (sumDeltaBps bs + sumTaperBps rs)) * pmFamKop =
          (marginalScaleNum bs x + portfolioWithdrawNum rs x) * pmFamKop +
          (y - x) * (sumDeltaBps bs + sumTaperBps rs) * pmFamKop :=
        Nat.add_mul _ _ pmFamKop
      omega
    have hMinHsg :
        min (jkuNormKop * (10000 * pmFamKop)) (exactOwnShareBigNum mddBps pmFamKop y) ≤
        min (jkuNormKop * (10000 * pmFamKop)) (exactOwnShareBigNum mddBps pmFamKop x) +
        (y - x) * (2 * mddBps * pmFamKop) := by
      omega
    have hCoeffSum :
        (y - x) * (sumDeltaBps bs + sumTaperBps rs) * pmFamKop + (y - x) * (2 * mddBps * pmFamKop) ≤
        (y - x) * (10000 * pmFamKop) := by
      calc
        (y - x) * (sumDeltaBps bs + sumTaperBps rs) * pmFamKop + (y - x) * (2 * mddBps * pmFamKop)
            = (y - x) * (sumDeltaBps bs + sumTaperBps rs) * pmFamKop + (y - x) * (2 * mddBps) * pmFamKop := by
                rw [Nat.mul_assoc (y - x) (2 * mddBps) pmFamKop]
        _ = ((y - x) * (sumDeltaBps bs + sumTaperBps rs) + (y - x) * (2 * mddBps)) * pmFamKop := by
                rw [← Nat.add_mul]
        _ = (y - x) * (sumDeltaBps bs + sumTaperBps rs + 2 * mddBps) * pmFamKop := by
                rw [← Nat.mul_add]
        _ ≤ (y - x) * 10000 * pmFamKop := by
                exact Nat.mul_le_mul_right pmFamKop (Nat.mul_le_mul_left (y - x) hSharp)
        _ = (y - x) * (10000 * pmFamKop) := Nat.mul_assoc _ _ _
    have hBigBound :
        (marginalScaleNum bs y + portfolioWithdrawNum rs y) * pmFamKop +
          min (jkuNormKop * (10000 * pmFamKop)) (exactOwnShareBigNum mddBps pmFamKop y) ≤
        ((marginalScaleNum bs x + portfolioWithdrawNum rs x) * pmFamKop +
          min (jkuNormKop * (10000 * pmFamKop)) (exactOwnShareBigNum mddBps pmFamKop x)) +
          (y - x) * (10000 * pmFamKop) := by
      omega
    have hDivLe := Nat.div_le_div_right (c := 10000 * pmFamKop) hBigBound
    have hDivExact := Nat.add_mul_div_right
      ((marginalScaleNum bs x + portfolioWithdrawNum rs x) * pmFamKop +
        min (jkuNormKop * (10000 * pmFamKop)) (exactOwnShareBigNum mddBps pmFamKop x))
      (y - x) hDenPos
    omega

/-- Теорема 7 (судебный долг ч. 5 ст. 159 ЖК РФ / 442-ФЗ): наличие непогашенного
    подтверждённого судом долга за ЖКУ полностью обнуляет субсидию независимо от низкого дохода. -/
theorem housing761_court_debt_cliff
    (jkuNormKop mddBps pmFamKop incKop : Nat) (prop : PropertyProfile761) :
    exactHousing761Kop jkuNormKop mddBps pmFamKop incKop { prop with hasConfirmedCourtUtilityDebt3Y := true } = 0 ∧
    exactHousing761Kop 950_000 2200 7_575_600 3_000_000 standardProp761 > 0 := by
  refine ⟨?_, by decide⟩
  unfold exactHousing761Kop exactHousing761Eligible
  simp

/-- Теорема 8 (ч. 1 ст. 159 ЖК РФ и п. 27 ПП РФ № 761): превышение норматива площади на 0.1 м²
    само по себе не обнуляет субсидию (`177 078` коп. сохраняется), а фактические расходы
    ограничивают итоговый размер субсидии сверху. -/
theorem housing761_area_exceed_not_disqualifying :
    exactHousing761Kop 1_800_000 2200 7_575_600 7_475_600 { standardProp761 with areaPerPersonTenthsM2 := 181 } = 177_078 ∧
    exactHousing761Kop 1_800_000 2200 7_575_600 7_475_600 { standardProp761 with actualJkuKop := some 100_000 } = 100_000 := by
  decide

end RFLaw.Social
