namespace RFLaw.Social

/-!
# Механизм-дизайн социальной поддержки: Единое пособие (ПП РФ № 2330)

Формальная модель единого пособия на детей (ФЗ № 81-ФЗ, ПП РФ от 16.12.2022 № 2330,
параметры 2026 года с правилом 8 МРОТ):
1. Доказательство «ловушки бедности» (`universalBenefit_povertyTrap`): превышение дохода
   семьи на +100 ₽/мес сверх 4×ПМ обнуляет пособие и отнимает > 200 000 ₽/год чистого
   дохода; превышение процентов по вкладу на +100 ₽/год сверх 1 ПМ (`universalBenefit_depositCliff`)
   также обнуляет > 200 000 ₽/год выплат.
2. Доказательство нарушения монотонности семейного благосостояния (`universalBenefit_violates_familyMonotone`).
3. Конструктивная бесшовная альтернатива `seamlessBenefitKop` (постепенное снижение выплаты
   с коэффициентом `taperBps ≤ 10000` сверх порога `thresholdKop`), сохраняющая строгую
   монотонность чистого семейного дохода (`seamlessBenefit_familyMonotone`) и полную защиту
   наиболее бедных семей (`seamlessBenefit_preserves_poorest`).
-/

structure FamilyProfile where
  adults                    : Nat
  children                  : Nat
  monthlyIncomeKop          : Nat
  annualDepositInterestKop  : Nat
  pmPerCapitaKop            : Nat
  pmChildKop                : Nat
  mrotKop                   : Nat
  minMrotMult               : Nat
  hasValidZeroIncomeReason  : Bool
  adultIncomesAnnualKop     : Option (List Nat) := none
  adultValidZeroReasons     : Option (List Bool) := none
  depositClosed6MonthsAgo   : Bool := false
  deriving Repr, DecidableEq

inductive BenefitDenialReason where
  | none
  | noChildren
  | incomeAbovePM
  | depositAbovePM
  | belowMinMrotRule
  deriving Repr, DecidableEq

structure CurrentBenefitResult where
  eligible                    : Bool
  ratePct                     : Nat
  monthlyBenefitKop           : Nat
  annualBenefitKop            : Nat
  denial                      : BenefitDenialReason
  monthlyMarginToPmCliffKop   : Nat
  deriving Repr, DecidableEq

def calcCurrentUniversalBenefit (p : FamilyProfile) : CurrentBenefitResult :=
  let pmFamilyKop := (p.adults + p.children) * p.pmPerCapitaKop
  if p.children == 0 then
    { eligible := false, ratePct := 0, monthlyBenefitKop := 0, annualBenefitKop := 0,
      denial := .noChildren, monthlyMarginToPmCliffKop := 0 }
  else if p.monthlyIncomeKop > pmFamilyKop then
    { eligible := false, ratePct := 0, monthlyBenefitKop := 0, annualBenefitKop := 0,
      denial := .incomeAbovePM, monthlyMarginToPmCliffKop := 0 }
  else if !p.depositClosed6MonthsAgo && p.annualDepositInterestKop > p.pmPerCapitaKop then
    { eligible := false, ratePct := 0, monthlyBenefitKop := 0, annualBenefitKop := 0,
      denial := .depositAbovePM, monthlyMarginToPmCliffKop := pmFamilyKop - p.monthlyIncomeKop }
  else
    let failsMrot :=
      match p.adultIncomesAnnualKop with
      | none => !p.hasValidZeroIncomeReason && p.monthlyIncomeKop * 12 < p.adults * p.minMrotMult * p.mrotKop
      | some incs =>
          let reasons := p.adultValidZeroReasons.getD []
          (List.range incs.length).any fun i =>
            let incI := incs.getD i 0
            let rsnI := reasons.getD i false
            !rsnI && incI < p.minMrotMult * p.mrotKop
    if failsMrot then
      { eligible := false, ratePct := 0, monthlyBenefitKop := 0, annualBenefitKop := 0,
        denial := .belowMinMrotRule, monthlyMarginToPmCliffKop := pmFamilyKop - p.monthlyIncomeKop }
    else
      let b50 := (p.children * p.pmChildKop * 5000) / 10000
      let b75 := (p.children * p.pmChildKop * 7500) / 10000
      let b100 := p.children * p.pmChildKop
      let (pct, mon) :=
        if p.monthlyIncomeKop + b50 > pmFamilyKop then (50, b50)
        else if p.monthlyIncomeKop + b75 > pmFamilyKop then (75, b75)
        else (100, b100)
      { eligible := true, ratePct := pct, monthlyBenefitKop := mon, annualBenefitKop := mon * 12,
        denial := .none, monthlyMarginToPmCliffKop := pmFamilyKop - p.monthlyIncomeKop }

def totalCurrentMonthlyKop (p : FamilyProfile) : Nat :=
  p.monthlyIncomeKop + (calcCurrentUniversalBenefit p).monthlyBenefitKop

def seamlessBenefitKop (baseMonthlyKop thresholdKop taperBps monthlyIncKop : Nat) : Nat :=
  baseMonthlyKop - ((monthlyIncKop - thresholdKop) * taperBps) / 10000

def totalSeamlessMonthlyKop (baseMonthlyKop thresholdKop taperBps monthlyIncKop : Nat) : Nat :=
  monthlyIncKop + seamlessBenefitKop baseMonthlyKop thresholdKop taperBps monthlyIncKop

def FamilyIncomeMonotone (f : Nat → Nat) : Prop :=
  ∀ x y : Nat, x ≤ y → f x ≤ f y

/-- Типичная семья 2026 года (2 взрослых + 2 ребёнка, федеральные ПМ 18 939 ₽ и 18 371 ₽,
    МРОТ 27 093 ₽, порог 8 МРОТ без уважительной причины нулевого дохода). -/
def cashierFamily2026 (monthlyIncKop depositKop : Nat) : FamilyProfile :=
  { adults := 2
    children := 2
    monthlyIncomeKop := monthlyIncKop
    annualDepositInterestKop := depositKop
    pmPerCapitaKop := 1_893_900
    pmChildKop := 1_837_100
    mrotKop := 2_709_300
    minMrotMult := 8
    hasValidZeroIncomeReason := false }

def defaultSeamlessTaperBps : Nat := 5000

/-- Теорема 1 («Ловушка бедности» по доходу): премия +100 ₽/мес на пороге 4×ПМ (75 756 ₽ -> 75 856 ₽)
    лишает семью более 200 000 ₽/год чистого совокупного дохода. -/
theorem universalBenefit_povertyTrap :
    totalCurrentMonthlyKop (cashierFamily2026 7_585_600 0) * 12 + 20_000_000 <
      totalCurrentMonthlyKop (cashierFamily2026 7_575_600 0) * 12 := by
  decide

/-- Теорема 2 («Обрыв вклада»): превышение процентов по банковским вкладам на +100 ₽/год
    сверх ПМ на душу населения обнуляет пособие размером > 200 000 ₽/год. -/
theorem universalBenefit_depositCliff :
    (calcCurrentUniversalBenefit (cashierFamily2026 7_575_600 1_893_900)).annualBenefitKop ≥ 20_000_000 ∧
    (calcCurrentUniversalBenefit (cashierFamily2026 7_575_600 1_903_900)).annualBenefitKop = 0 := by
  decide

/-- Теорема 3: действующая пороговая модель единого пособия нарушает монотонность
    чистого благосостояния семьи (`FamilyIncomeMonotone`). -/
theorem universalBenefit_violates_familyMonotone :
    ¬ FamilyIncomeMonotone (fun inc => totalCurrentMonthlyKop (cashierFamily2026 inc 0)) := by
  intro hMono
  have hEx := hMono 7_575_600 7_585_600 (by omega)
  dsimp only at hEx
  have hTrap := universalBenefit_povertyTrap
  omega

/-- Теорема 4 (главная теорема реформы): при любой ставке постепенного снижения
    `taperBps ≤ 10000` (≤ 100%) итоговый доход семьи не убывает (`f x ≤ f y` при `x ≤ y`). -/
theorem seamlessBenefit_familyMonotone (base th taperBps : Nat) (hTaper : taperBps ≤ 10000) :
    FamilyIncomeMonotone (totalSeamlessMonthlyKop base th taperBps) := by
  intro x y hxy
  unfold totalSeamlessMonthlyKop seamlessBenefitKop
  have hSub : y - th ≤ (x - th) + (y - x) := by omega
  have hMul1 : (y - th) * taperBps ≤ ((x - th) + (y - x)) * taperBps :=
    Nat.mul_le_mul_right taperBps hSub
  have hDist : ((x - th) + (y - x)) * taperBps = (x - th) * taperBps + (y - x) * taperBps :=
    Nat.add_mul (x - th) (y - x) taperBps
  have hMul2 : (y - x) * taperBps ≤ (y - x) * 10000 :=
    Nat.mul_le_mul_left (y - x) hTaper
  have hNum : (y - th) * taperBps ≤ (x - th) * taperBps + (y - x) * 10000 := by omega
  have hDivLe : ((y - th) * taperBps) / 10000 ≤
      ((x - th) * taperBps + (y - x) * 10000) / 10000 :=
    Nat.div_le_div_right hNum
  have hDivExact : ((x - th) * taperBps + (y - x) * 10000) / 10000 =
      ((x - th) * taperBps) / 10000 + (y - x) :=
    Nat.add_mul_div_right ((x - th) * taperBps) (y - x) (by omega)
  omega

/-- Теорема 5 (защита беднейших): до порога нуждаемости `inc ≤ th` бесшовное пособие
    выплачивается в полном размере `base` без каких-либо сокращений. -/
theorem seamlessBenefit_preserves_poorest (base th taperBps inc : Nat) (hLe : inc ≤ th) :
    seamlessBenefitKop base th taperBps inc = base := by
  unfold seamlessBenefitKop
  have hZero : inc - th = 0 := by omega
  simp [hZero]

/-- Теорема 6 (специализация канона 2026): бесшовное правило 50%-го сглаживания
    (`defaultSeamlessTaperBps = 5000`) гарантирует монотонность для всех семей РФ. -/
theorem seamlessBenefit_default2026_monotone (base th : Nat) :
    FamilyIncomeMonotone (totalSeamlessMonthlyKop base th defaultSeamlessTaperBps) :=
  seamlessBenefit_familyMonotone base th defaultSeamlessTaperBps (by decide)

/-- Теорема 7 (равенство на ступенях по ст. 10 81-ФЗ):
    точное равенство `доход + 50% == ПМ` и `доход + 75% == ПМ` допускает переход
    на повышенную ступень (75% и 100% соответственно), а закрытый счёт не лишает права. -/
theorem universalBenefit_equality_steps :
    (calcCurrentUniversalBenefit (cashierFamily2026 5_738_500 0)).ratePct = 75 ∧
    (calcCurrentUniversalBenefit (cashierFamily2026 4_819_950 0)).ratePct = 100 ∧
    (calcCurrentUniversalBenefit { cashierFamily2026 7_575_600 5_000_000 with depositClosed6MonthsAgo := true }).eligible = true := by
  decide

end RFLaw.Social
