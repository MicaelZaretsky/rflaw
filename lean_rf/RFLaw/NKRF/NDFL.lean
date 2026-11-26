/-
  RFLaw.NKRF.NDFL — Прогрессивный НДФЛ (5 ступеней, ст. 224 п. 1 и 1.1 в ред. 176-ФЗ),
  корректный помесячный учёт права на детский вычет с переносом неиспользованной суммы
  в пределах налогового периода (п. 3 ст. 210, пп. 4 п. 1 ст. 218 НК РФ, порог 450 000 ₽)
  и округление по ст. 52(6).
-/

import RFLaw.NKRF.Types

namespace RFLaw.NKRF

def ndflBracketsMain : List (Kopecks × Bps) :=
  [ (240_000_000,   1300)
  , (500_000_000,   1500)
  , (2_000_000_000, 1800)
  , (5_000_000_000, 2000) ]

def ndflBracketsDiv : List (Kopecks × Bps) :=
  [ (240_000_000, 1300) ]

def childDedLimitKop : Kopecks := 45_000_000

def monthlyChildDedKop (numChildren : Nat) (singleParent : Bool) : Kopecks :=
  let base :=
    if numChildren == 0 then 0
    else if numChildren == 1 then 140_000
    else if numChildren == 2 then 140_000 + 280_000
    else 140_000 + 280_000 + (numChildren - 2) * 600_000
  if singleParent then 2 * base else base

structure NdflProfile where
  monthlySalaryKop : Kopecks
  month6BonusKop   : Kopecks := 0
  dividendsKop     : Kopecks := 0
  numChildren      : Nat := 0
  singleParent     : Bool := false
  deriving Repr, DecidableEq

/-- Начисление права на вычет по списку помесячных доходов с переносом неиспользованного
    остатка на последующие месяцы года при условии `cumul ≤ 450 000 ₽`. -/
def annualChildDedByMonths (pays : List Kopecks) (numChildren : Nat) (singleParent : Bool) : Kopecks :=
  let mDed := monthlyChildDedKop numChildren singleParent
  let rec loop (cumul entitled : Kopecks) : List Kopecks → Kopecks
    | [] => entitled
    | pay :: rest =>
        let newCumul := cumul + pay
        let nextEntitled := if newCumul ≤ childDedLimitKop then entitled + mDed else entitled
        loop newCumul nextEntitled rest
  let totalSal := pays.foldl (· + ·) 0
  min totalSal (loop 0 0 pays)

def annualChildDedKop (p : NdflProfile) : Kopecks :=
  let pays := (List.range 12).map (fun i =>
    p.monthlySalaryKop + (if i == 5 then p.month6BonusKop else 0))
  annualChildDedByMonths pays p.numChildren p.singleParent

structure NdflResult where
  annualSalaryKop : Kopecks
  appliedDedKop   : Kopecks
  taxBaseSalKop   : Kopecks
  taxSalaryRub    : Rubles
  taxDividendsRub : Rubles
  totalNdflRub    : Rubles
  netIncomeKop    : Nat
  deriving Repr, DecidableEq

def calcNdflMonthly (monthlyPays : List Kopecks) (dividendsKop : Kopecks)
    (numChildren : Nat) (singleParent : Bool) : NdflResult :=
  let yrSal := monthlyPays.foldl (· + ·) 0
  let ded := annualChildDedByMonths monthlyPays numChildren singleParent
  let baseSal := yrSal - ded
  let salMil := steppedTaxMillions baseSal ndflBracketsMain 2200 0
  let taxSal := (salMil + 500_000) / 1_000_000
  let divMil := steppedTaxMillions dividendsKop ndflBracketsDiv 1500 0
  let taxDiv := (divMil + 500_000) / 1_000_000
  let totalTax := taxSal + taxDiv
  let totalInc := yrSal + dividendsKop
  { annualSalaryKop := yrSal,
    appliedDedKop := ded,
    taxBaseSalKop := baseSal,
    taxSalaryRub := taxSal,
    taxDividendsRub := taxDiv,
    totalNdflRub := totalTax,
    netIncomeKop := totalInc - min totalInc (totalTax * 100) }

def calcNdfl (p : NdflProfile) : NdflResult :=
  let pays := (List.range 12).map (fun i =>
    p.monthlySalaryKop + (if i == 5 then p.month6BonusKop else 0))
  calcNdflMonthly pays p.dividendsKop p.numChildren p.singleParent

theorem ndfl_appliedDed_le_salary (pays : List Kopecks) (kids : Nat) (single : Bool) :
    annualChildDedByMonths pays kids single ≤ pays.foldl (· + ·) 0 := by
  unfold annualChildDedByMonths
  exact Nat.min_le_left _ _

#guard (calcNdfl { monthlySalaryKop := 0, month6BonusKop := 50_000_000 }).totalNdflRub = 65_000
#guard (calcNdfl { monthlySalaryKop := 25_000_000 }).totalNdflRub = 402_000
#guard (calcNdfl { monthlySalaryKop := 500_000_000 }).totalNdflRub = 11_602_000
#guard (calcNdfl { monthlySalaryKop := 0, month6BonusKop := 500_000_000, dividendsKop := 500_000_000 }).taxDividendsRub = 702_000

-- Проверка переноса неиспользованного детского вычета (янв-фев по 0, март-июнь по 5 млн коп.)
#guard (calcNdflMonthly [0, 0, 5_000_000, 5_000_000, 5_000_000, 5_000_000, 5_000_000, 5_000_000, 5_000_000, 5_000_000, 5_000_000, 5_000_000] 0 1 false).appliedDedKop = 1_540_000

end RFLaw.NKRF
