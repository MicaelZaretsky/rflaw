/-
  RFLaw.NKRF.USN_NDS — Юридически точная помесячная модель НК РФ (2025 vs 2026):
  1. Помесячные страховые взносы в копейках с учётом ЕПВБ (в т.ч. для льготы МСП > 1.5 МРОТ:
     30% в пределах ЕПВБ, 15.1% свыше ЕПВБ до 1.5 МРОТ, 15% свыше 1.5 МРОТ).
  2. Помесячный слёт с УСН с 1-го числа месяца превышения лимита (п. 4 ст. 346.13 НК РФ).
  3. Помесячное возникновение обязанности по НДС / перехода 5%->7% со следующего месяца
     (п. 5 ст. 145, п. 8 ст. 164 НК РФ).
  4. Выделение НДС из цены `.vatIncluded` по расчётным ставкам 5/105, 7/107, 20/120, 22/122
     с исключением НДС из базы УСН (Письмо ФНС № СД-4-3/11836@).
  5. Уменьшение УСН-6 на уплаченные взносы (до 50% для работодателей, до 100% для ИП без
     работников, п. 3.1 ст. 346.21 НК РФ) и единая бухгалтерская база расходов (ФОТ + взносы).
  6. Хронологический расчёт НПД (422-ФЗ) по списку чеков до 2.4 млн ₽.
-/

import RFLaw.NKRF.Types

namespace RFLaw.NKRF

structure YearConfig where
  vatExemptCapKop    : Kopecks
  vat5ThresholdKop   : Kopecks
  usnIncomeCapKop    : Kopecks
  usnOsCapKop        : Kopecks
  stdVatBps          : Bps
  epvbPerEmpKop      : Kopecks
  mrot15MonthlyKop   : Kopecks
  mspOnlyPrioOkved   : Bool
  deriving Repr, DecidableEq

def cfg2025 : YearConfig :=
  { vatExemptCapKop  := 6_000_000_000,
    vat5ThresholdKop := 25_000_000_000,
    usnIncomeCapKop  := 45_000_000_000,
    usnOsCapKop      := 20_000_000_000,
    stdVatBps        := 2000,
    epvbPerEmpKop    := 275_900_000,
    mrot15MonthlyKop := 3_366_000,
    mspOnlyPrioOkved := false }

def cfg2026 : YearConfig :=
  { vatExemptCapKop  := 2_000_000_000,
    vat5ThresholdKop := 27_250_000_000,
    usnIncomeCapKop  := 49_050_000_000,
    usnOsCapKop      := 21_800_000_000,
    stdVatBps        := 2200,
    epvbPerEmpKop    := 297_900_000,
    mrot15MonthlyKop := 4_063_950,
    mspOnlyPrioOkved := true }

def yearConfig : TaxYear → YearConfig
  | .y2025 => cfg2025
  | .y2026 => cfg2026

inductive UsnObject where
  | income6
  | incomeMinusExp15
  deriving Repr, DecidableEq

inductive VatChoice where
  | reduced5_7
  | standardWithDed
  deriving Repr, DecidableEq

inductive PriceMode where
  | vatExcluded
  | vatIncluded
  deriving Repr, DecidableEq

structure MonthlyBizInput where
  grossRevenueKop   : Kopecks
  nonWageExpenseKop : Kopecks := 0
  inputVatKop       : Kopecks := 0
  osValueKop        : Kopecks := 0
  deriving Repr, DecidableEq

structure BizProfileV2 where
  year                : TaxYear
  usnObj              : UsnObject
  vatChoice           : VatChoice := .reduced5_7
  priceMode           : PriceMode := .vatExcluded
  prevYearIncomeKop   : Kopecks
  months              : List MonthlyBizInput
  employeesCount      : Nat := 0
  monthlyWageKop      : Kopecks := 0
  fixedIpInsuranceKop : Kopecks := 0
  isMsp               : Bool := true
  priorityOkved       : Bool := false
  prioRevShareBps     : Nat := 0
  deriving Repr, DecidableEq

def uniformYearMonths (annualGrossKop annualNonWageExpKop annualInputVatKop osValueKop : Kopecks) :
    List MonthlyBizInput :=
  let g1 := annualGrossKop / 12
  let gRem := annualGrossKop % 12
  let e1 := annualNonWageExpKop / 12
  let eRem := annualNonWageExpKop % 12
  let v1 := annualInputVatKop / 12
  let vRem := annualInputVatKop % 12
  (List.range 12).map (fun i =>
    if i == 11 then
      { grossRevenueKop   := g1 + gRem,
        nonWageExpenseKop := e1 + eRem,
        inputVatKop       := v1 + vRem,
        osValueKop        := osValueKop }
    else
      { grossRevenueKop   := g1,
        nonWageExpenseKop := e1,
        inputVatKop       := v1,
        osValueKop        := osValueKop })

/-- Общий тариф страховых взносов за месяц на 1 сотрудника в 10⁻⁴ копейках (`Kopecks * Bps`). -/
def generalMonthMil (wage cumBefore epvb : Kopecks) : Nat :=
  let remEpvb := epvb - min cumBefore epvb
  let inEpvb := min wage remEpvb
  let overEpvb := wage - inEpvb
  inEpvb * 3000 + overEpvb * 1510

/-- Льготный тариф МСП за месяц на 1 сотрудника (ст. 427 НК РФ) с учётом ЕПВБ. -/
def mspMonthMil (wage cumBefore epvb mrot15 : Kopecks) : Nat :=
  let remEpvb := epvb - min cumBefore epvb
  let inEpvb := min wage remEpvb
  let underMrot := min wage mrot15
  let overMrot := wage - underMrot
  let underInEpvb := min underMrot inEpvb
  let underOverEpvb := underMrot - underInEpvb
  underInEpvb * 3000 + underOverEpvb * 1510 + overMrot * 1500

def calcInsuranceMonthlyKop (cfg : YearConfig) (p : BizProfileV2) (numMonths : Nat) : Kopecks :=
  if p.employeesCount == 0 || p.monthlyWageKop == 0 then 0
  else
    let mspOk := p.isMsp && (!cfg.mspOnlyPrioOkved || (p.priorityOkved && p.prioRevShareBps ≥ 7000))
    let rec loop (m : Nat) (cumWage accKop : Kopecks) : Kopecks :=
      match m with
      | 0 => accKop
      | k + 1 =>
          let oneMil :=
            if mspOk then mspMonthMil p.monthlyWageKop cumWage cfg.epvbPerEmpKop cfg.mrot15MonthlyKop
            else generalMonthMil p.monthlyWageKop cumWage cfg.epvbPerEmpKop
          let monthKop := (p.employeesCount * oneMil + 5000) / 10_000
          loop k (cumWage + p.monthlyWageKop) (accKop + monthKop)
    loop numMonths 0 0

/-- Уменьшение УСН «Доходы 6%» на страховые взносы по п. 3.1 ст. 346.21 НК РФ. -/
def applyUsn6Deduction (hasEmployees : Bool) (rawTaxRub insRub : Rubles) : Rubles :=
  if hasEmployees then
    rawTaxRub - min insRub (rawTaxRub / 2)
  else
    rawTaxRub - min insRub rawTaxRub

structure BizResultV2 where
  keptUsnFullYear   : Bool
  usnLossMonth      : Option Nat
  finalVatBps       : Bps
  usnNetRevKop      : Kopecks
  osnoNetRevKop     : Kopecks
  usnTaxRub         : Rubles
  profitTaxRub      : Rubles
  minTaxTriggered   : Bool
  vatPayableKop     : Kopecks
  vatPayableRub     : Rubles
  insuranceYearKop  : Kopecks
  insuranceYearRub  : Rubles
  totalBurdenRub    : Rubles
  netProfitKop      : Int
  deriving Repr, DecidableEq

private def monthNetAndOutVat (pm : PriceMode) (grossKop : Kopecks) (vatBps : Bps) :
    Kopecks × Kopecks :=
  if vatBps == 0 then
    (grossKop, 0)
  else
    match pm with
    | .vatExcluded => (grossKop, roundBpsToKop grossKop vatBps)
    | .vatIncluded =>
        let vat := calcVatIncludedKop grossKop vatBps
        (grossKop - vat, vat)

private structure LoopState where
  stillUsn         : Bool
  usnLossMonth     : Option Nat
  vatActive        : Bool
  vat7Active       : Bool
  cumUsnRevKop     : Kopecks
  usnNetRevKop     : Kopecks
  usnExpKop        : Kopecks
  osnoNetRevKop    : Kopecks
  osnoExpKop       : Kopecks
  vatPayableKop    : Kopecks
  totalGrossKop    : Kopecks
  totalNonWageKop  : Kopecks
  totalPayrollKop  : Kopecks
  lastVatBps       : Bps

def calcBusinessMonthly (p : BizProfileV2) : BizResultV2 :=
  let cfg := yearConfig p.year
  let nMonths := p.months.length
  let insEmpKop := calcInsuranceMonthlyKop cfg p nMonths
  let totalInsKop := insEmpKop + (if p.employeesCount == 0 then p.fixedIpInsuranceKop else 0)
  let payrollPerMonthKop := p.employeesCount * p.monthlyWageKop
  let insPerMonthApproxKop := if nMonths == 0 then 0 else insEmpKop / nMonths
  let insMonthRemKop := if nMonths == 0 then 0 else insEmpKop % nMonths
  let initVatActive := p.prevYearIncomeKop > cfg.vatExemptCapKop
  let initVat7Active := p.prevYearIncomeKop > cfg.vat5ThresholdKop
  let initState : LoopState := {
    stillUsn := true, usnLossMonth := none,
    vatActive := initVatActive, vat7Active := initVat7Active,
    cumUsnRevKop := 0, usnNetRevKop := 0, usnExpKop := 0,
    osnoNetRevKop := 0, osnoExpKop := 0, vatPayableKop := 0,
    totalGrossKop := 0, totalNonWageKop := 0, totalPayrollKop := 0, lastVatBps := 0
  }
  let rec stepMonths (idx : Nat) (st : LoopState) : List MonthlyBizInput → LoopState
    | [] => st
    | mi :: rest =>
        let monthNo := idx + 1
        let insThisMonth :=
          if monthNo == nMonths then insPerMonthApproxKop + insMonthRemKop
          else insPerMonthApproxKop
        let monthExpBase := mi.nonWageExpenseKop + payrollPerMonthKop + insThisMonth
        let vatBpsPre : Bps :=
          if !st.stillUsn then cfg.stdVatBps
          else if !st.vatActive then 0
          else match p.vatChoice with
          | .standardWithDed => cfg.stdVatBps
          | .reduced5_7 => if st.vat7Active then 700 else 500
        let (netPre, _) := monthNetAndOutVat p.priceMode mi.grossRevenueKop vatBpsPre
        let lostThisMonth := st.stillUsn &&
          ((st.cumUsnRevKop + netPre > cfg.usnIncomeCapKop) || (mi.osValueKop > cfg.usnOsCapKop))
        let isUsnMonth := st.stillUsn && !lostThisMonth
        let st' :=
          if isUsnMonth then
            let withDed := st.vatActive && (p.vatChoice == .standardWithDed)
            let (netRev, outVat) := monthNetAndOutVat p.priceMode mi.grossRevenueKop vatBpsPre
            let dedVat := if withDed then mi.inputVatKop else 0
            let payVat := if outVat > dedVat then outVat - dedVat else 0
            let nextCum := st.cumUsnRevKop + netRev
            let nextVatActive := st.vatActive || (nextCum > cfg.vatExemptCapKop)
            let nextVat7Active := st.vat7Active || (nextCum > cfg.vat5ThresholdKop)
            { st with
              vatActive := nextVatActive,
              vat7Active := nextVat7Active,
              cumUsnRevKop := nextCum,
              usnNetRevKop := st.usnNetRevKop + netRev,
              usnExpKop := st.usnExpKop + monthExpBase,
              vatPayableKop := st.vatPayableKop + payVat,
              totalGrossKop := st.totalGrossKop + mi.grossRevenueKop,
              totalNonWageKop := st.totalNonWageKop + mi.nonWageExpenseKop,
              totalPayrollKop := st.totalPayrollKop + payrollPerMonthKop,
              lastVatBps := vatBpsPre }
          else
            let vatBpsOsno := cfg.stdVatBps
            let (netRev, outVat) := monthNetAndOutVat p.priceMode mi.grossRevenueKop vatBpsOsno
            let payVat := if outVat > mi.inputVatKop then outVat - mi.inputVatKop else 0
            { st with
              stillUsn := false,
              usnLossMonth := match st.usnLossMonth with | some m => some m | none => some monthNo,
              osnoNetRevKop := st.osnoNetRevKop + netRev,
              osnoExpKop := st.osnoExpKop + monthExpBase,
              vatPayableKop := st.vatPayableKop + payVat,
              totalGrossKop := st.totalGrossKop + mi.grossRevenueKop,
              totalNonWageKop := st.totalNonWageKop + mi.nonWageExpenseKop,
              totalPayrollKop := st.totalPayrollKop + payrollPerMonthKop,
              lastVatBps := vatBpsOsno }
        stepMonths (idx + 1) st' rest
  let fin := stepMonths 0 initState p.months
  let hasEmp := p.employeesCount > 0
  let (usnRub, minTrig) :=
    if fin.usnNetRevKop == 0 then (0, false)
    else match p.usnObj with
    | .income6 =>
        let raw := taxByBps fin.usnNetRevKop 600
        let insRubForDed := roundKopecksArt52 totalInsKop
        (applyUsn6Deduction hasEmp raw insRubForDed, false)
    | .incomeMinusExp15 =>
        let base := if fin.usnNetRevKop > fin.usnExpKop then fin.usnNetRevKop - fin.usnExpKop else 0
        let regMil := base * 1500
        let minMil := fin.usnNetRevKop * 100
        if minMil > regMil then (taxByBps fin.usnNetRevKop 100, true)
        else (taxByBps base 1500, false)
  let profitBase := if fin.osnoNetRevKop > fin.osnoExpKop then fin.osnoNetRevKop - fin.osnoExpKop else 0
  let profitRub := taxByBps profitBase 2500
  let vatRub := roundKopecksArt52 fin.vatPayableKop
  let insRub := roundKopecksArt52 totalInsKop
  let totalBurden := usnRub + profitRub + vatRub + insRub
  -- Денежный поток: при `.vatIncluded` покупатель платит `gross`, НДС вычитается один раз
  -- через `vatPayableKop`; при `.vatExcluded` `totalGrossKop = totalNetRev` (нагрузка на маржу).
  let netKop : Int :=
    (fin.totalGrossKop : Int) - (fin.totalNonWageKop : Int) - (fin.totalPayrollKop : Int) -
    ((usnRub + profitRub) * 100 : Int) - (fin.vatPayableKop : Int) - (totalInsKop : Int)
  { keptUsnFullYear  := fin.stillUsn,
    usnLossMonth     := fin.usnLossMonth,
    finalVatBps      := fin.lastVatBps,
    usnNetRevKop     := fin.usnNetRevKop,
    osnoNetRevKop    := fin.osnoNetRevKop,
    usnTaxRub        := usnRub,
    profitTaxRub     := profitRub,
    minTaxTriggered  := minTrig,
    vatPayableKop    := fin.vatPayableKop,
    vatPayableRub    := vatRub,
    insuranceYearKop := totalInsKop,
    insuranceYearRub := insRub,
    totalBurdenRub   := totalBurden,
    netProfitKop     := netKop }

inductive NpdClientKind where
  | individual
  | legalEntity
  deriving Repr, DecidableEq

structure NpdReceipt where
  clientKind : NpdClientKind
  amountKop  : Kopecks
  deriving Repr, DecidableEq

inductive NpdStatus where
  | withinNpd
  | overLimit2400k
  deriving Repr, DecidableEq

structure NpdResultV2 where
  status        : NpdStatus
  npdBaseKop    : Kopecks
  excessNdflKop : Kopecks
  npdTaxRub     : Rubles
  ndflTaxRub    : Rubles
  totalTaxRub   : Rubles
  deriving Repr, DecidableEq

def npdLimitKop : Kopecks := 240_000_000

/-- Хронологический расчёт налога НПД (422-ФЗ): чек, превысивший 2.4 млн ₽, и последующие
    уже облагаются НДФЛ 13%, а не пропорционально делятся задним числом. -/
def calcNpdChrono (receipts : List NpdReceipt) : NpdResultV2 :=
  let rec loop (cumKop physNpdKop corpNpdKop excessKop : Kopecks) (lost : Bool) :
      List NpdReceipt → (Kopecks × Kopecks × Kopecks × Bool)
    | [] => (physNpdKop, corpNpdKop, excessKop, lost)
    | r :: rest =>
        if lost || (cumKop + r.amountKop > npdLimitKop) then
          loop (cumKop + r.amountKop) physNpdKop corpNpdKop (excessKop + r.amountKop) true rest
        else
          match r.clientKind with
          | .individual  => loop (cumKop + r.amountKop) (physNpdKop + r.amountKop) corpNpdKop excessKop false rest
          | .legalEntity => loop (cumKop + r.amountKop) physNpdKop (corpNpdKop + r.amountKop) excessKop false rest
  let (physKop, corpKop, excKop, lost) := loop 0 0 0 0 false receipts
  let npdMil := physKop * 400 + corpKop * 600
  let npdRub := (npdMil + 500_000) / 1_000_000
  let ndflRub := taxByBps excKop 1300
  { status := if lost then .overLimit2400k else .withinNpd,
    npdBaseKop := physKop + corpKop,
    excessNdflKop := excKop,
    npdTaxRub := npdRub,
    ndflTaxRub := ndflRub,
    totalTaxRub := npdRub + ndflRub }

structure VatHystState where
  reducedActive   : Bool
  quartersElapsed : Nat
  deriving Repr, DecidableEq

inductive HystVerdict where
  | allowedStandardVat
  | blockedByHyst12Q (quartersRemaining : Nat)
  deriving Repr, DecidableEq

def stepHystQuarter (st : VatHystState) (reqSwitchToStd droppedOrExemptArt145 : Bool) :
    VatHystState × HystVerdict :=
  if droppedOrExemptArt145 then
    ({ reducedActive := false, quartersElapsed := 0 }, .allowedStandardVat)
  else if !st.reducedActive then
    (st, .allowedStandardVat)
  else
    let nextQ := st.quartersElapsed + 1
    if !reqSwitchToStd then
      ({ reducedActive := true, quartersElapsed := nextQ }, .allowedStandardVat)
    else if st.quartersElapsed ≥ 12 then
      ({ reducedActive := false, quartersElapsed := 0 }, .allowedStandardVat)
    else
      ({ reducedActive := true, quartersElapsed := nextQ }, .blockedByHyst12Q (12 - st.quartersElapsed))

end RFLaw.NKRF
