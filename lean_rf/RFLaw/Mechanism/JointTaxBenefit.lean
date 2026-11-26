import RFLaw.Mechanism.TaxTrilemma
import RFLaw.Social.UniversalBenefit

namespace RFLaw.Mechanism
open RFLaw.Social

/-!
# Композиционная теория налогов и пособий (Joint Tax–Benefit Stability)

Решение открытой проблемы композиционного механизм-дизайна:
даже если каждый налог и каждое социальное пособие по отдельности монотонны
(`NetMonotone` и `FamilyIncomeMonotone`), их совместное наложение может порождать
совокупный предельный налог `EMTR > 100%` («композиционная хрупкость»).

Доказываются 8 универсальных теорем:
1. `individual_monotone_not_joint_monotone`: две индивидуально монотонные программы
   (налог 13% + две адресные выплаты со сглаживанием 50% и 45% = 108%) при наложении
   нарушают `FamilyIncomeMonotone`.
2. `portfolioWithdrawNum_inc`: ограниченность прироста совокупного снятия пособий
   сверху `(y - x) * sumTaperBps rs`.
3. `joint_tax_benefit_monotone`: **Главная теорема композиционной стабильности** — при
   `sumDeltaBps bs + sumTaperBps rs ≤ 10000` (≤ 100%) итоговый чистый доход семьи
   `jointNetIncomeKop bs rs` строго монотонен для всех `x ≤ y : Nat`.
4. `joint_work_incentive_floor`: при `sumDeltaBps bs + sumTaperBps rs ≤ 10000 - floorBps`
   семья гарантированно сохраняет долю `floorBps` с каждого лишнего рубля (с точностью 1 коп.).
5. `seamless_extra_cost_bounded`: максимальная нагрузка на бюджет не превышает суммы
   базовых назначений `portfolioBaseSum rs`.
6. `seamless_benefit_zero_above_exit`: выше точки полного выхода `x ≥ exitThreshold`
   все пособия автоматически обнуляются и система совпадает с чистым остатком `x - marginalScaleKop bs x`.
7. `russian_triple_trap_2026`: формализация «тройного обрыва» (НДФЛ 13% + ПП № 2330 + ПП № 761 ЖКХ).
8. `joint_russian_reform_2026_monotone`: единая бесшовная реформа РФ 2026 (`13% + 40% + 22% = 75%`)
   строго монотонна на всей числовой прямой.
-/

structure SeamlessBenefitSpec where
  baseKop      : Nat
  thresholdKop : Nat
  taperBps     : Nat
  deriving Repr, DecidableEq

def portfolioBaseSum : List SeamlessBenefitSpec → Nat
  | []        => 0
  | r :: rest => r.baseKop + portfolioBaseSum rest

def sumTaperBps : List SeamlessBenefitSpec → Nat
  | []        => 0
  | r :: rest => r.taperBps + sumTaperBps rest

def benefitWithdrawNum (r : SeamlessBenefitSpec) (x : Nat) : Nat :=
  min (r.baseKop * 10000) ((x - r.thresholdKop) * r.taperBps)

def portfolioWithdrawNum (rs : List SeamlessBenefitSpec) (x : Nat) : Nat :=
  match rs with
  | []        => 0
  | r :: rest => benefitWithdrawNum r x + portfolioWithdrawNum rest x

def jointWithdrawKop (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec) (x : Nat) : Nat :=
  min (x + portfolioBaseSum rs) ((marginalScaleNum bs x + portfolioWithdrawNum rs x) / 10000)

/-- Совокупный чистый доход семьи после маржинального налога `bs` и единого портфеля
    бесшовных пособий `rs` (единое целочисленное деление исключает пограничные срывы). -/
def jointNetIncomeKop (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec) (x : Nat) : Nat :=
  x + portfolioBaseSum rs - jointWithdrawKop bs rs x

/-- Наивная аддитивная композиция: налог 13%, пособие ПП № 2330 со сглаживанием 50%
    и жилищная субсидия со сглаживанием 45% (каждый закон по отдельности монотонен,
    но сумма маржинальных изъятий равна 108% > 100%). -/
def naiveAdditiveJoint2026 (baseSoc thSoc baseJku thJku x : Nat) : Nat :=
  (x - marginalScaleKop [(0, 1300)] x)
  + seamlessBenefitKop baseSoc thSoc 5000 x
  + seamlessBenefitKop baseJku thJku 4500 x

/-- Теорема 1 (композиционная хрупкость): даже когда НДФЛ (13%), единое пособие (50%)
    и жилищная субсидия (45%) по отдельности строго монотонны (`NetMonotone` /
    `FamilyIncomeMonotone`), их совместное применение нарушает монотонность семьи! -/
theorem individual_monotone_not_joint_monotone :
    NetMonotone (marginalScaleKop [(0, 1300)]) ∧
    FamilyIncomeMonotone (totalSeamlessMonthlyKop 2_000_000 0 5000) ∧
    FamilyIncomeMonotone (totalSeamlessMonthlyKop 1_000_000 0 4500) ∧
    ¬ FamilyIncomeMonotone (naiveAdditiveJoint2026 2_000_000 0 1_000_000 0) := by
  refine ⟨marginalScale_netMonotone [(0, 1300)] (by decide),
          seamlessBenefit_familyMonotone 2_000_000 0 5000 (by decide),
          seamlessBenefit_familyMonotone 1_000_000 0 4500 (by decide), ?_⟩
  intro hMono
  have hEx := hMono 100_000 200_000 (by omega)
  dsimp only [naiveAdditiveJoint2026] at hEx
  revert hEx
  decide

private theorem min_sub_le (A B C : Nat) (h : B ≤ C + D) : min A B ≤ min A C + D := by
  omega

/-- Теорема 2: прирост числителя совокупного снятия пособий ограничен величиной `(y - x) * sumTaperBps rs`. -/
theorem portfolioWithdrawNum_inc (rs : List SeamlessBenefitSpec) {x y : Nat} (hxy : x ≤ y) :
    portfolioWithdrawNum rs y ≤ portfolioWithdrawNum rs x + (y - x) * sumTaperBps rs := by
  induction rs with
  | nil => simp [portfolioWithdrawNum]
  | cons r rest ih =>
      simp only [portfolioWithdrawNum, sumTaperBps, benefitWithdrawNum]
      have hSub : y - r.thresholdKop ≤ (x - r.thresholdKop) + (y - x) := by omega
      have hMul : (y - r.thresholdKop) * r.taperBps ≤ ((x - r.thresholdKop) + (y - x)) * r.taperBps :=
        Nat.mul_le_mul_right r.taperBps hSub
      have hDist : ((x - r.thresholdKop) + (y - x)) * r.taperBps =
          (x - r.thresholdKop) * r.taperBps + (y - x) * r.taperBps :=
        Nat.add_mul (x - r.thresholdKop) (y - x) r.taperBps
      have hMin : min (r.baseKop * 10000) ((y - r.thresholdKop) * r.taperBps) ≤
          min (r.baseKop * 10000) ((x - r.thresholdKop) * r.taperBps) + (y - x) * r.taperBps := by
        omega
      have hSumMul : (y - x) * (r.taperBps + sumTaperBps rest) =
          (y - x) * r.taperBps + (y - x) * sumTaperBps rest :=
        Nat.mul_add (y - x) r.taperBps (sumTaperBps rest)
      omega

private theorem portfolioWithdrawNum_bounded (rs : List SeamlessBenefitSpec) (x : Nat) :
    portfolioWithdrawNum rs x ≤ portfolioBaseSum rs * 10000 := by
  induction rs with
  | nil => simp [portfolioWithdrawNum, portfolioBaseSum]
  | cons r rest ih =>
      simp only [portfolioWithdrawNum, portfolioBaseSum, benefitWithdrawNum]
      have hMin : min (r.baseKop * 10000) ((x - r.thresholdKop) * r.taperBps) ≤ r.baseKop * 10000 :=
        Nat.min_le_left _ _
      have hMul : (r.baseKop + portfolioBaseSum rest) * 10000 =
          r.baseKop * 10000 + portfolioBaseSum rest * 10000 :=
        Nat.add_mul r.baseKop (portfolioBaseSum rest) 10000
      omega

/-- Теорема 3 (Главная теорема композиционной стабильности): если сумма маржинальных ставок
    налогов `sumDeltaBps bs` и снижения всех пособий `sumTaperBps rs` не превышает `10000` (100%),
    совокупный чистый доход семьи строго монотонен для всех `x ≤ y : Nat`. -/
theorem joint_tax_benefit_monotone
    (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec)
    (hComp : sumDeltaBps bs + sumTaperBps rs ≤ 10000) :
    FamilyIncomeMonotone (jointNetIncomeKop bs rs) := by
  intro x y hxy
  unfold jointNetIncomeKop jointWithdrawKop
  have hTax := marginalScaleNum_inc bs hxy
  have hBen := portfolioWithdrawNum_inc rs hxy
  have hMulSum : (y - x) * (sumDeltaBps bs + sumTaperBps rs) ≤ (y - x) * 10000 :=
    Nat.mul_le_mul_left (y - x) hComp
  have hDist : (y - x) * (sumDeltaBps bs + sumTaperBps rs) =
      (y - x) * sumDeltaBps bs + (y - x) * sumTaperBps rs :=
    Nat.mul_add (y - x) (sumDeltaBps bs) (sumTaperBps rs)
  have hNumBound :
      marginalScaleNum bs y + portfolioWithdrawNum rs y ≤
      (marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * 10000 := by omega
  have hDivLe :
      (marginalScaleNum bs y + portfolioWithdrawNum rs y) / 10000 ≤
      ((marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * 10000) / 10000 :=
    Nat.div_le_div_right hNumBound
  have hDivExact :
      ((marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * 10000) / 10000 =
      (marginalScaleNum bs x + portfolioWithdrawNum rs x) / 10000 + (y - x) :=
    Nat.add_mul_div_right (marginalScaleNum bs x + portfolioWithdrawNum rs x) (y - x) (by omega)
  omega

private theorem div_add_floor_le (a b d : Nat) (hd : 0 < d) :
    (a + b) / d ≤ a / d + b / d + 1 := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.div_add_mod b d
  have h3 := Nat.div_add_mod (a + b) d
  have hm1 := Nat.mod_lt a hd
  have hm2 := Nat.mod_lt b hd
  have hMul : d * ((a + b) / d) < d * (a / d + b / d + 2) := by
    have hDist : d * (a / d + b / d + 2) = d * (a / d) + d * (b / d) + d + d := by
      simp [Nat.mul_add]
      omega
    omega
  have hLt : (a + b) / d < a / d + b / d + 2 := Nat.lt_of_mul_lt_mul_left hMul
  omega

private theorem divSum_le_income_plus_base (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec)
    (hZero : marginalScaleKop bs 0 = 0) (hSum : sumDeltaBps bs ≤ 10000) (z : Nat) :
    (marginalScaleNum bs z + portfolioWithdrawNum rs z) / 10000 ≤ z + portfolioBaseSum rs := by
  have hPort := portfolioWithdrawNum_bounded rs z
  have hTaxNum : marginalScaleNum bs z ≤ z * 10000 + 9999 := by
    have hTi := marginalScaleNum_inc bs (Nat.zero_le z)
    have hSub0 : z - 0 = z := by omega
    rw [hSub0] at hTi
    have hMt : z * sumDeltaBps bs ≤ z * 10000 := Nat.mul_le_mul_left z hSum
    have hm := Nat.div_add_mod (marginalScaleNum bs 0) 10000
    have hlt := Nat.mod_lt (marginalScaleNum bs 0) (by omega : 0 < 10000)
    unfold marginalScaleKop at hZero
    omega
  have hBoth : marginalScaleNum bs z + portfolioWithdrawNum rs z ≤
      9999 + (z + portfolioBaseSum rs) * 10000 := by
    have hm := Nat.add_mul z (portfolioBaseSum rs) 10000
    omega
  have hBothDiv :
      (marginalScaleNum bs z + portfolioWithdrawNum rs z) / 10000 ≤
      (9999 + (z + portfolioBaseSum rs) * 10000) / 10000 :=
    Nat.div_le_div_right hBoth
  have hEx := Nat.add_mul_div_right 9999 (z + portfolioBaseSum rs) (by omega : 0 < 10000)
  omega

private theorem marginalScaleKop_zero_implies_le (bs : List (Nat × Nat))
    (hZero : marginalScaleKop bs 0 = 0) (hSum : sumDeltaBps bs ≤ 10000) (x : Nat) :
    marginalScaleKop bs x ≤ x := by
  unfold marginalScaleKop at hZero ⊢
  have hTaxInc := marginalScaleNum_inc bs (Nat.zero_le x)
  have hSub0 : x - 0 = x := by omega
  rw [hSub0] at hTaxInc
  have hMulTax : x * sumDeltaBps bs ≤ x * 10000 := Nat.mul_le_mul_left x hSum
  have hMod : marginalScaleNum bs 0 < 10000 := by
    have hm := Nat.div_add_mod (marginalScaleNum bs 0) 10000
    have hlt := Nat.mod_lt (marginalScaleNum bs 0) (by omega : 0 < 10000)
    omega
  have hD : marginalScaleNum bs x / 10000 ≤ (9999 + x * 10000) / 10000 :=
    Nat.div_le_div_right (by omega)
  have hE := Nat.add_mul_div_right 9999 x (by omega : 0 < 10000)
  omega

/-- Теорема 4 (нижняя граница стимула к труду): если на старте налог 0 и суммарное изъятие
    `≤ 10000 - floorBps`, семья гарантированно сохраняет долю `floorBps / 10000` от прибавки
    дохода (с точностью 1 коп.). -/
theorem joint_work_incentive_floor
    (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec) (floorBps : Nat)
    (hZero : marginalScaleKop bs 0 = 0)
    (hFloorLe : floorBps ≤ 10000)
    (hComp : sumDeltaBps bs + sumTaperBps rs ≤ 10000 - floorBps)
    {x y : Nat} (hxy : x ≤ y) :
    ((y - x) * floorBps) / 10000 ≤
      (jointNetIncomeKop bs rs y - jointNetIncomeKop bs rs x) + 1 := by
  have hSumBs : sumDeltaBps bs ≤ 10000 := by omega
  have hDivSumX := divSum_le_income_plus_base bs rs hZero hSumBs x
  have hDivSumY := divSum_le_income_plus_base bs rs hZero hSumBs y
  unfold jointNetIncomeKop jointWithdrawKop
  have hMinX : min (x + portfolioBaseSum rs) ((marginalScaleNum bs x + portfolioWithdrawNum rs x) / 10000) =
      (marginalScaleNum bs x + portfolioWithdrawNum rs x) / 10000 := Nat.min_eq_right hDivSumX
  have hMinY : min (y + portfolioBaseSum rs) ((marginalScaleNum bs y + portfolioWithdrawNum rs y) / 10000) =
      (marginalScaleNum bs y + portfolioWithdrawNum rs y) / 10000 := Nat.min_eq_right hDivSumY
  rw [hMinX, hMinY]
  have hTax := marginalScaleNum_inc bs hxy
  have hBen := portfolioWithdrawNum_inc rs hxy
  have hDist1 : (y - x) * (sumDeltaBps bs + sumTaperBps rs) =
      (y - x) * sumDeltaBps bs + (y - x) * sumTaperBps rs :=
    Nat.mul_add (y - x) (sumDeltaBps bs) (sumTaperBps rs)
  have hMulBound : (y - x) * (sumDeltaBps bs + sumTaperBps rs) ≤ (y - x) * (10000 - floorBps) :=
    Nat.mul_le_mul_left (y - x) hComp
  have hNumBound :
      marginalScaleNum bs y + portfolioWithdrawNum rs y ≤
      (marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * (10000 - floorBps) := by omega
  have hDivLe :
      (marginalScaleNum bs y + portfolioWithdrawNum rs y) / 10000 ≤
      ((marginalScaleNum bs x + portfolioWithdrawNum rs x) + (y - x) * (10000 - floorBps)) / 10000 :=
    Nat.div_le_div_right hNumBound
  have hDivAdd := div_add_floor_le
    (marginalScaleNum bs x + portfolioWithdrawNum rs x) ((y - x) * (10000 - floorBps)) 10000 (by omega)
  have hShareSum : ((y - x) * floorBps) / 10000 + ((y - x) * (10000 - floorBps)) / 10000 ≤ y - x := by
    have hMulEq : (y - x) * floorBps + (y - x) * (10000 - floorBps) = (y - x) * 10000 := by
      have hd := Nat.mul_add (y - x) floorBps (10000 - floorBps)
      have hS : floorBps + (10000 - floorBps) = 10000 := by omega
      rw [← hd, hS]
    have h1 := Nat.div_add_mod ((y - x) * floorBps) 10000
    have h2 := Nat.div_add_mod ((y - x) * (10000 - floorBps)) 10000
    omega
  omega

/-- Теорема 5 (бюджетный потолок реформы): при `sumDeltaBps bs ≤ 10000` (и нулевом старте)
    совокупный чистый доход семьи никогда не превышает суммы чистого трудового дохода и
    паспорта базовых выплат `portfolioBaseSum rs`. -/
theorem seamless_extra_cost_bounded
    (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec)
    (hNonConf : marginalScaleKop bs 0 = 0 ∧ sumDeltaBps bs ≤ 10000) (x : Nat) :
    jointNetIncomeKop bs rs x ≤ (x - marginalScaleKop bs x) + portfolioBaseSum rs := by
  have hLe := marginalScaleKop_zero_implies_le bs hNonConf.1 hNonConf.2 x
  unfold marginalScaleKop at hLe
  unfold jointNetIncomeKop jointWithdrawKop marginalScaleKop
  have hDivMono : marginalScaleNum bs x / 10000 ≤
      (marginalScaleNum bs x + portfolioWithdrawNum rs x) / 10000 :=
    Nat.div_le_div_right (by omega)
  omega

/-- Порог полного выхода для одного пособия `r`. -/
def benefitExitKop (r : SeamlessBenefitSpec) : Nat :=
  if r.taperBps == 0 then r.thresholdKop
  else r.thresholdKop + (r.baseKop * 10000 + r.taperBps - 1) / r.taperBps

/-- Все пособия полностью обнулены выше общего порога выхода `rs`:
    `∀ r ∈ rs, (r.taperBps > 0 ∧ r.baseKop * 10000 ≤ (x - r.thresholdKop) * r.taperBps)`
    влечёт точное совпадение `jointNetIncomeKop` с чистым посленалоговым доходом. -/
theorem seamless_benefit_zero_above_exit
    (bs : List (Nat × Nat)) (rs : List SeamlessBenefitSpec) (x : Nat)
    (hNonConf : marginalScaleKop bs x ≤ x)
    (hExited : ∀ r ∈ rs, r.baseKop * 10000 ≤ (x - r.thresholdKop) * r.taperBps) :
    jointNetIncomeKop bs rs x = x - marginalScaleKop bs x := by
  have hExact : portfolioWithdrawNum rs x = portfolioBaseSum rs * 10000 := by
    induction rs with
    | nil => simp [portfolioWithdrawNum, portfolioBaseSum]
    | cons r rest ih =>
        simp only [portfolioWithdrawNum, portfolioBaseSum, benefitWithdrawNum]
        have hr : r.baseKop * 10000 ≤ (x - r.thresholdKop) * r.taperBps :=
          hExited r List.mem_cons_self
        have hMin : min (r.baseKop * 10000) ((x - r.thresholdKop) * r.taperBps) = r.baseKop * 10000 :=
          Nat.min_eq_left hr
        have hRest := ih (fun m hm => hExited m (List.mem_cons_of_mem r hm))
        have hAddMul : (r.baseKop + portfolioBaseSum rest) * 10000 =
            r.baseKop * 10000 + portfolioBaseSum rest * 10000 :=
          Nat.add_mul r.baseKop (portfolioBaseSum rest) 10000
        rw [hMin, hRest, hAddMul]
  unfold marginalScaleKop at hNonConf
  unfold jointNetIncomeKop jointWithdrawKop marginalScaleKop
  rw [hExact]
  have hDivExact : (marginalScaleNum bs x + portfolioBaseSum rs * 10000) / 10000 =
      marginalScaleNum bs x / 10000 + portfolioBaseSum rs :=
    Nat.add_mul_div_right (marginalScaleNum bs x) (portfolioBaseSum rs) (by omega)
  rw [hDivExact]
  have hMin : min (x + portfolioBaseSum rs) (marginalScaleNum bs x / 10000 + portfolioBaseSum rs) =
      marginalScaleNum bs x / 10000 + portfolioBaseSum rs := Nat.min_eq_right (by omega)
  rw [hMin]
  omega

/-! ### Российская модель: Жилищная субсидия ПП РФ № 761 + НДФЛ + ПП РФ № 2330 -/

/-- Действующая жилищная субсидия по ПП РФ № 761 (упрощённая пороговая модель в коп./мес):
    при доходе не выше `ceilingKop` оплата ЖКХ ограничивается долей `mddBps` (22% = 2200)
    от дохода; при превышении `ceilingKop` право на субсидию теряется скачком до 0. -/
def housingSubsidy761Kop (jkuNormKop mddBps ceilingKop monthlyIncKop : Nat) : Nat :=
  if monthlyIncKop > ceilingKop then 0
  else
    let ownShare := (monthlyIncKop * mddBps) / 10000
    jkuNormKop - ownShare

/-- Теорема (жилищная субсидия ограничена региональным стандартом ЖКХ). -/
theorem housingSubsidy761_bounded_by_norm (jkuNormKop mddBps ceilingKop inc : Nat) :
    housingSubsidy761Kop jkuNormKop mddBps ceilingKop inc ≤ jkuNormKop := by
  unfold housingSubsidy761Kop
  split
  · omega
  · exact Nat.sub_le jkuNormKop _

/-- Совокупный месячный чистый бюджет семьи 2026 г. при действующем праве
    (НДФЛ 13% + Единое пособие ПП № 2330 + Жилищная субсидия ПП № 761). -/
def currentTripleBudget2026Kop (monthlyIncKop : Nat) : Nat :=
  let tax := (monthlyIncKop * 1300) / 10000
  let ben := (calcCurrentUniversalBenefit (cashierFamily2026 monthlyIncKop 0)).monthlyBenefitKop
  let hsg := housingSubsidy761Kop 950_000 2200 7_575_600 monthlyIncKop
  (monthlyIncKop - tax) + ben + hsg

/-- Теорема 7 (российский «тройной обрыв» 2026 г.): премия +100 ₽/мес на границе `75 756 ₽ → 75 856 ₽`
    при одновременном действии НДФЛ, ПП № 2330 и ПП № 761 снижает чистый бюджет семьи более чем на 18 000 ₽/мес
    (> 216 000 ₽/год) и грубо нарушает монотонность. -/
theorem russian_triple_trap_2026 :
    currentTripleBudget2026Kop 7_585_600 + 1_800_000 < currentTripleBudget2026Kop 7_575_600 ∧
    ¬ FamilyIncomeMonotone currentTripleBudget2026Kop := by
  refine ⟨by decide, ?_⟩
  intro hMono
  have hEx := hMono 7_575_600 7_585_600 (by omega)
  revert hEx
  decide

/-- Канонический единый бесшовный пакет реформы РФ 2026:
    НДФЛ (13%) + Единое пособие ПП № 2330 (сглаживание 40%) + Жилищная субсидия ПП № 761 (22%)
    = 75% суммарного изъятия (семья гарантированно оставляет минимум 25 коп. с каждого рубля). -/
def russianReformTax2026 : List (Nat × Nat) :=
  [(0, 1300)]

def russianReformBenefits2026 (baseSoc thSoc baseJku thJku : Nat) : List SeamlessBenefitSpec :=
  [ { baseKop := baseSoc, thresholdKop := thSoc, taperBps := 4000 }
  , { baseKop := baseJku, thresholdKop := thJku, taperBps := 2200 } ]

/-- Теорема 8 (Единая бесшовная реформа РФ 2026): совместное действие НДФЛ 13%,
    единого пособия (40%) и жилищной субсидии (22%) гарантированно монотонно
    для всех доходов и любых семей/регионов РФ. -/
theorem joint_russian_reform_2026_monotone (baseSoc thSoc baseJku thJku : Nat) :
    FamilyIncomeMonotone (jointNetIncomeKop russianReformTax2026 (russianReformBenefits2026 baseSoc thSoc baseJku thJku)) :=
  joint_tax_benefit_monotone
    russianReformTax2026
    (russianReformBenefits2026 baseSoc thSoc baseJku thJku)
    (by simp [russianReformTax2026, russianReformBenefits2026, sumDeltaBps, sumTaperBps])

end RFLaw.Mechanism
