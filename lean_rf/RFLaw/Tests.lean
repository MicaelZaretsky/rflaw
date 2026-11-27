/-
  RFLaw.Tests — Исполняемые регрессионные `#guard`-проверки (бывшие «псевдотеоремы»
  и новые контрольные кейсы v2: ст. 5 НК РФ, иерархия НПА, НК РФ по ФНС, обрывы,
  хронологический НПД, DSL round-trip и проверка коллизий/бланкетов).
-/

import RFLaw

namespace RFLaw.Tests
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Bitemporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket.Amendments
open RFLaw.Blanket
open RFLaw.NormLogic
open RFLaw.NormLogic.DSL
open RFLaw.NKRF
open RFLaw.VerifiedBills
open RFLaw.Mechanism
open RFLaw.ProofCarrying
open RFLaw.Social

-- 1. Темпоральность и исправление бага п. 1 ст. 5 НК РФ
#guard (minLegalEntry (ValidDate.mk! 2025 11 28) (.taxWorseningArt5 .year)).toYMD = 20260101
#guard (minLegalEntry (ValidDate.mk! 2025 12 5) (.taxWorseningArt5 .year)).toYMD = 20270101
#guard (minLegalEntry (ValidDate.mk! 2025 12 1) (.taxWorseningArt5 .quarter)).toYMD = 20260401
#guard (minLegalEntry (ValidDate.mk! 2025 12 1) (.taxWorseningArt5 .month)).toYMD = 20260201
#guard (shiftToNextWorkingDay [20260101, 20260102] (ValidDate.mk! 2026 1 1)).toYMD = 20260105

-- 2. Иерархия НПА (исправление subjectLaw и симметричного lex specialis)
private def testAct (id : String) (kind : NpaKind) (eo : Nat := 1) : ActMetadata :=
  { actId := id, kind := kind, regime := .generalFz5,
    adoptedDate := ValidDate.mk! 2025 1 1,
    publishedDate := some (ValidDate.mk! 2025 1 1),
    eoOrder := eo }

#guard outcomeKind (resolveConflict
  { normId := "Указ", actMeta := testAct "Указ" .presDecree, scope := .federalArt71 }
  { normId := "ЗаконСубъекта", actMeta := testAct "ЗаконСубъекта" .subjectLaw, scope := .jointArt72 }) = .kFirst

#guard outcomeKind (resolveConflict
  { normId := "ЗаконСубъекта73", actMeta := testAct "ЗС73" .subjectLaw, scope := .exclusiveSubjectArt73 }
  { normId := "ФЗ", actMeta := testAct "ФЗ" .fzOrCode, scope := .federalArt71 }) = .kFirst

#guard outcomeKind (resolveConflict
  { normId := "А", actMeta := testAct "ФЗ1" .fzOrCode, scope := .federalArt71, specialOverIds := ["Б"] }
  { normId := "Б", actMeta := testAct "ФЗ2" .fzOrCode, scope := .federalArt71, specialOverIds := ["А"] }) = .kUnresolved

-- 3. Налоговые обрывы и контрольные расчёты НК РФ (ст. 218, 427, 145, 346.13, 346.21)
-- 3.1. Обрыв ст. 218 НК РФ (450 000 ₽ на 3 детей)
#guard
  let below := calcNdfl { monthlySalaryKop := 7_500_000, month6BonusKop := 0, numChildren := 3 }
  let above := calcNdfl { monthlySalaryKop := 7_500_000, month6BonusKop := 100, numChildren := 3 }
  above.netIncomeKop < below.netIncomeKop && above.totalNdflRub = below.totalNdflRub + 1326

-- 3.2. Взносы МСП 2026 г. для оклада 60 000 ₽ -> ровно 15 095.93 ₽ (1 509 593 коп.)
#guard
  let oneMil := mspMonthMil 6_000_000 0 cfg2026.epvbPerEmpKop cfg2026.mrot15MonthlyKop
  (oneMil + 5000) / 10_000 = 1_509_593

-- 3.3. Обрыв 69.99% vs 70.00% ОКВЭД в 2026 г. (20 сотр. по 100 000 ₽/мес)
#guard
  let p70 : BizProfileV2 := {
    year := .y2026, usnObj := .income6, prevYearIncomeKop := 1_000_000_000,
    months := uniformYearMonths 1_000_000_000 0 0 0,
    employeesCount := 20, monthlyWageKop := 10_000_000,
    isMsp := true, priorityOkved := true, prioRevShareBps := 7000 }
  let p69 := { p70 with prioRevShareBps := 6999 }
  (calcBusinessMonthly p70).insuranceYearRub < (calcBusinessMonthly p69).insuranceYearRub

-- 3.4. Выделение НДС 5/105 (Письмо ФНС № СД-4-3/11836@): 105 000 ₽ -> НДС 5 000 ₽, база УСН 100 000 ₽
#guard
  let pInc : BizProfileV2 := {
    year := .y2026, usnObj := .income6, vatChoice := .reduced5_7, priceMode := .vatIncluded,
    prevYearIncomeKop := 3_000_000_000,
    months := uniformYearMonths 12_600_000 0 0 0 }
  let r := calcBusinessMonthly pInc
  r.vatPayableRub = 6_000 && r.usnNetRevKop = 12_000_000 && r.usnTaxRub = 7_200 && r.netProfitKop = 11_280_000

-- 3.5. Помесячное уменьшение УСН-6 на взносы (ИП без работников 100%, работодатель <= 50%)
#guard
  let ip := calcBusinessMonthly {
    year := .y2026, usnObj := .income6, prevYearIncomeKop := 1_000_000_000,
    months := uniformYearMonths 100_000_000 0 0 0,
    employeesCount := 0, fixedIpInsuranceKop := 5_739_000 }
  let emp := calcBusinessMonthly {
    year := .y2026, usnObj := .income6, prevYearIncomeKop := 1_000_000_000,
    months := uniformYearMonths 100_000_000 0 0 0,
    employeesCount := 1, monthlyWageKop := 5_000_000 }
  ip.usnTaxRub = 2_610 && emp.usnTaxRub = 30_000

-- 3.6. Помесячный слёт с УСН в мае (месяц 5) по п. 4 ст. 346.13 НК РФ
#guard
  let ms := (List.range 12).map (fun _ => { grossRevenueKop := 10_000_000_000 : MonthlyBizInput })
  let res := calcBusinessMonthly {
    year := .y2026, usnObj := .income6, vatChoice := .reduced5_7,
    prevYearIncomeKop := 40_000_000_000, months := ms }
  res.keptUsnFullYear = false && res.usnLossMonth = some 5 && res.finalVatBps = 2200

-- 3.7. Хронологический НПД (422-ФЗ): чек сверх 2.4 млн уходит в 13%
#guard
  let r := calcNpdChrono [
    { clientKind := .individual, amountKop := 200_000_000 },
    { clientKind := .legalEntity, amountKop := 50_000_000 }
  ]
  r.status = .overLimit2400k && r.npdTaxRub = 80_000 && r.ndflTaxRub = 65_000

-- 4. Round-trip русского DSL и отсутствие ложных тревог ПП № 96 на расчётной норме
private def sampleCardText : String :=
"НОРМА: НК-145-тест
АКТ: 425-ФЗ
ВИД: ФЗ
РЕЖИМ: НАЛОГ_КВАРТАЛ
ПРИНЯТ: 2025-11-28
ОПУБЛИКОВАН: 2025-11-28
ВСТУПАЕТ: 2026-01-01
УТРАТИЛ: НЕТ
ЕО: 17
МИНЮСТ: НЕТ
ВЕДЕНИЕ: ФЕДЕРАЛЬНОЕ
СПЕЦ_НАД: НЕТ
ОТРАСЛЬ: НК_РФ
КЛАСС: РАСЧЕТНАЯ
ОБЛАСТЬ: гл.21
ЕСЛИ: (режимУСН И доходПред <= 2000000000)
КРОМЕ: подакциз
ТО: ПРАВО(ПлательщикУСН, Применять освобождение от НДС)
ССЫЛКИ: НЕТ
ФОИВ_ОТКР: НЕТ"

#guard
  match parseNormCard sampleCardText with
  | .error _ => false
  | .ok n =>
      (auditPP96v2 n = []) &&
      (match parseNormCard (printNormCard n) with
       | .ok n' => n' == n
       | .error _ => false)

-- 5. Битемпоральность (ст. 5 НК, КС exTunc/proFuturo, ВС АПК 311) и клеточное разбиение v3
private def worseningTaxBa : BitemporalAct :=
  { actMeta := {
      actId := "Ухудш-Налог-05Дек", kind := .fzOrCode, regime := .taxWorseningArt5 .year,
      adoptedDate := ValidDate.mk! 2025 12 5, publishedDate := some (ValidDate.mk! 2025 12 5),
      declaredEffective := some (ValidDate.mk! 2027 1 1), eoOrder := 1 } }

private def ksProFuturoBa : BitemporalAct :=
  { actMeta := {
      actId := "Норма-КС-Отсрочка", kind := .fzOrCode, regime := .generalFz5,
      adoptedDate := ValidDate.mk! 2025 1 1, publishedDate := some (ValidDate.mk! 2025 1 1),
      declaredEffective := some (ValidDate.mk! 2025 1 11), eoOrder := 1 },
    ksOverride := some (.proFuturo (ValidDate.mk! 2026 4 1) (ValidDate.mk! 2026 10 1)) }

#guard isApplicableAt worseningTaxBa (ValidDate.mk! 2026 6 1) (ValidDate.mk! 2027 5 1) = false
#guard isApplicableAt ksProFuturoBa (ValidDate.mk! 2026 5 1) (ValidDate.mk! 2026 6 1) = true
#guard isApplicableAt ksProFuturoBa (ValidDate.mk! 2026 5 1) (ValidDate.mk! 2026 10 1) = false
#guard (snapInt [20_000_000, 27_250_000] 25_000_000 = 20_000_001)
#guard isCorpusConsistentDec nkrfBase2026 (ValidDate.mk! 2026 2 15) = true
#guard isCorpusConsistentDec nkrfDraft2026 (ValidDate.mk! 2026 2 15) = false
#guard isNormDeadDec deadSubsidyNorm (ValidDate.mk! 2026 2 15) = true
#guard
  match synthesizeRepairPlan .preferLexSpecialis nkrfDraft2026 (ValidDate.mk! 2026 2 15) 16 with
  | some (plan, rep) =>
      !plan.isEmpty && isCleanCorpus rep (ValidDate.mk! 2026 3 10)
  | none => false

-- 6. Механизм-дизайн (v4): обрыв 425-ФЗ vs бесшовная маржинальная шкала
#guard seamlessVatKop 2_000_000_000 = 0
#guard seamlessVatKop 2_000_000_100 = 5
#guard 2_000_000_100 - cliffVatKop 2_000_000_100 < 2_000_000_000 - cliffVatKop 2_000_000_000
#guard 2_000_000_000 - seamlessVatKop 2_000_000_000 ≤ 2_000_000_100 - seamlessVatKop 2_000_000_100
#guard cliffVatKop 4_000_000_000 - (cliffVatKop 2_000_000_000 + cliffVatKop 2_000_000_000) = 200_000_000
#guard seamlessVatKop 4_000_000_000 - (seamlessVatKop 2_000_000_000 + seamlessVatKop 2_000_000_000) = 100_000_000

-- 7. Proof-Carrying Legal Decisions (v4): синтез, проверка и отказ на фальсификации
#guard
  let bools := [("режимУСН", true), ("отрасльОбщепит", true), ("выбранПонижНДС", true), ("подакциз", false)]
  let ints := [("доходПредГод", 2_500_000_000), ("доходТекГод", 2_500_000_000)]
  match produceDecisionFor nkrfRepaired2026 (ValidDate.mk! 2026 2 15) bools ints (some "Проект-ФЗ-Общепит-НДС0") with
  | .certified cert =>
      verifyCert nkrfRepaired2026 cert &&
      !(verifyCert nkrfRepaired2026 { cert with factBools := [("режимУСН", true), ("отрасльОбщепит", false), ("выбранПонижНДС", true), ("подакциз", false)] }) &&
      !(verifyCert nkrfRepaired2026 { cert with date := ValidDate.mk! 2025 12 1 })
  | _ => false

-- 8. Социальная защита (v5): ловушка бедности ПП РФ № 2330 и бесшовное единое пособие
#guard (calcCurrentUniversalBenefit (cashierFamily2026 7_575_600 0)).eligible = true
#guard (calcCurrentUniversalBenefit (cashierFamily2026 7_575_600 0)).ratePct = 50
#guard (calcCurrentUniversalBenefit (cashierFamily2026 7_575_600 0)).monthlyBenefitKop = 1_837_100
#guard (calcCurrentUniversalBenefit (cashierFamily2026 7_585_600 0)).denial = .incomeAbovePM
#guard (calcCurrentUniversalBenefit (cashierFamily2026 7_575_600 1_903_900)).denial = .depositAbovePM
#guard totalSeamlessMonthlyKop 1_837_100 7_575_600 5000 7_575_600 = 9_412_700
#guard totalSeamlessMonthlyKop 1_837_100 7_575_600 5000 7_585_600 = 9_417_700

-- 9. Композиционная теория и семантический дифф (v1.0)
#guard
  let rs := russianReformBenefits2026 1_837_100 7_575_600 950_000 0
  jointNetIncomeKop russianReformTax2026 rs 7_575_600 ≤ jointNetIncomeKop russianReformTax2026 rs 7_585_600
#guard
  match proveNonWorsening nkrfBase2026 nkrfBase2026 (ValidDate.mk! 2026 2 15) with
  | .nonWorsening => true
  | .worsening _ => false
#guard
  match proveNonWorsening nkrfBase2026 nkrfHikeDraft2026 (ValidDate.mk! 2026 2 15) with
  | .nonWorsening => false
  | .worsening _ => true
#guard
  match proveCorpusEquiv nkrfBase2026 nkrfBase2026 (ValidDate.mk! 2026 2 15) with
  | .equivalent => true
  | .diverges _ => false
#guard
  match proveCorpusEquiv nkrfBase2026 nkrfHikeDraft2026 (ValidDate.mk! 2026 2 15) with
  | .equivalent => false
  | .diverges _ => true
#guard
  match proveCorpusEquiv nkrfBase2026 [] (ValidDate.mk! 2026 2 15) with
  | .equivalent => false
  | .diverges _ => true

-- 10. Точное ПП № 761 (v1.1): квадратичный коэффициент K = Y / ПМ, удвоение EMTR и судебный долг
#guard exactOwnShare761Kop 2200 7_575_600 3_787_800 < (3_787_800 * 2200) / 10000
#guard exactHousing761Kop 950_000 2200 7_575_600 3_000_000 standardProp761 > 0
#guard exactHousing761Kop 950_000 2200 7_575_600 3_000_000 { standardProp761 with hasConfirmedCourtUtilityDebt3Y := true } = 0
#guard
  let net50 := jointExact761NetKop [(0, 1300)] [{ baseKop := 1_837_100, thresholdKop := 6_500_000, taperBps := 5000 }] 1_800_000 2200 7_575_600
  let net40 := jointExact761NetKop [(0, 1300)] [{ baseKop := 1_837_100, thresholdKop := 6_500_000, taperBps := 4000 }] 1_800_000 2200 7_575_600
  (net50 7_575_600 < net50 7_475_600) && (net40 7_475_600 ≤ net40 7_575_600)

-- 11. Межотраслевой граф бланкетных зависимостей (v1.2)
#guard
  let g : List BlanketEdge := [
    { srcNorm := "НК-ст284-ИТ", targetNorm := "ПП-реестр-ИТ", targetAct := "ПП-972", branch := "НК_РФ", isTargetActive := true },
    { srcNorm := "ПП-реестр-ИТ", targetNorm := "Приказ-Минцифры-Бланкет", targetAct := "Приказ-711", branch := "ИНФОРМ_ПРАВО", isTargetActive := false }
  ]
  !(hasCycleIn g) &&
  ("ПП-реестр-ИТ" ∈ cascadeAffectedAt g.length g) &&
  ("НК-ст284-ИТ" ∈ cascadeAffectedAt (g.length + 1) g)
#guard
  let loopG : List BlanketEdge := [
    { srcNorm := "Норма-Петля", targetNorm := "Норма-Петля", targetAct := "Омнибус-1", branch := "КОАП_РФ", isTargetActive := true }
  ]
  hasCycleIn loopG = true

-- 12. Вечный битемпоральный дифф (v1.3): «бомба замедленного действия» 2027-01-01
#guard
  match proveForeverNonWorsening nkrfBase2026 nkrfBase2026 (ValidDate.mk! 2026 2 15) with
  | .nonWorseningForever => true
  | .worseningAt _ _ => false
#guard
  match proveForeverNonWorsening nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15) with
  | .nonWorseningForever => false
  | .worseningAt dt _ => dt.toYMD = 20270101
#guard
  match proveForeverEquiv nkrfBase2026 nkrfTimeBomb2027 (ValidDate.mk! 2026 2 15) with
  | .equivForever => false
  | .divergesAt dt _ => dt.toYMD = 20270101

-- 13. Регрессионные проверки всех замечаний независимого аудита (5 очередных групп)
-- 13.1. Даты 5-ФЗ (ст. 6: +11 дней) и 247-ФЗ (обязательные окна 1 марта / 1 сентября)
#guard effectiveFrom?
  { actId := "ФЗ-обычный", kind := .fzOrCode, regime := .generalFz5,
    adoptedDate := ValidDate.mk! 2025 1 1, publishedDate := some (ValidDate.mk! 2025 1 1) } =
  some (ValidDate.mk! 2025 1 12)
#guard
  let act247 : ActMetadata :=
    { actId := "ФЗ-247", kind := .fzOrCode, regime := .mandatoryReq247,
      adoptedDate := ValidDate.mk! 2025 1 1, publishedDate := some (ValidDate.mk! 2025 1 1),
      declaredEffective := some (ValidDate.mk! 2025 10 15) }
  violatesEntryFloor act247 && (effectiveFrom? act247 = some (ValidDate.mk! 2026 3 1))

-- 13.2. Семантический PP № 96 (tt ∨ Q и P ∨ ¬P), уникальность ID в DSL, циклы и равноприоритетные сертификаты
#guard PP96Factor.competenceByVprave ∈ auditPP96v2
  { normId := "Орг-ТТ", actMeta := testAct "ФЗ" .fzOrCode, scope := .federalArt71,
    branch := .fzGeneral, normClass := .procedural, definitionScope := "проверка",
    premise := .or .tt (.bVar "Q"), effect := .officialPower "Орган" "Действие" (some 7) }
#guard PP96Factor.competenceByVprave ∈ auditPP96v2
  { normId := "Орг-Тавт", actMeta := testAct "ФЗ" .fzOrCode, scope := .federalArt71,
    branch := .fzGeneral, normClass := .procedural, definitionScope := "проверка",
    premise := .or (.bVar "P") (.not (.bVar "P")), effect := .officialPower "Орган" "Действие" (some 7) }

private def mkUncondRate (id : String) (r : Nat) (spec : List String := []) : LegalNorm :=
  { normId := id, actMeta := testAct "НК" .fzOrCode, scope := .federalArt71,
    specialOverIds := spec, branch := .nkRF, normClass := .substantiveCalc,
    definitionScope := "НДС", premise := .tt, effect := .taxRate "X" r }

#guard
  let nA := mkUncondRate "A" 500
  let nB := mkUncondRate "B" 700
  let d := ValidDate.mk! 2026 2 15
  let r1 := match produceDecision [nA, nB] d [] [] with | .unresolvedConflict _ => true | _ => false
  let r2 := match produceDecision [nB, nA] d [] [] with | .unresolvedConflict _ => true | _ => false
  let dupC := match proveCorpusConsistent [mkUncondRate "A" 500, mkUncondRate "A" 700] d with
    | .conflict _ _ => true | .consistent => false
  r1 && r2 && dupC

#guard (parseCorpusDsl (sampleCardText ++ "\n---\n" ++ sampleCardText)).isOk = false

#guard
  let nA := mkUncondRate "A" 500 ["B"]
  let nB := mkUncondRate "B" 700 ["C"]
  let nC := mkUncondRate "C" 900 ["A"]
  let d := ValidDate.mk! 2026 2 15
  let cycConf := match proveCorpusConsistent [nA, nB, nC] d with
    | .conflict _ c => c.kind == .priorityCycle
    | .consistent => false
  let cycCert := match produceDecision [nA, nB, nC] d [] [] with
    | .unresolvedConflict _ => true | _ => false
  cycConf && cycCert

#guard
  let nExc : LegalNorm :=
    { normId := "СтавкаИскл", actMeta := testAct "НК" .fzOrCode, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "НДС",
      premise := .tt, exceptions := [.bVar "естьОсвобождение"], effect := .taxRate "X" 500 }
  let d := ValidDate.mk! 2026 2 15
  let rMiss := match produceDecision [nExc] d [] [] with | .incompleteFacts _ _ => true | _ => false
  let nH1 := mkUncondRate "A" 500
  let nH2 := { mkUncondRate "B" 700 with premise := .hart "критерий" "закон" }
  let rHart := match produceDecision [nH1, nH2] d [] [] with | .hartEscalation _ _ => true | _ => false
  rMiss && rHart

-- 13.3. Налоговый дифф: самосравнение неоднозначного корпуса, новая обязанность и новый налог
#guard
  let nA := mkUncondRate "A" 500
  let nB := mkUncondRate "B" 700
  let nObl : LegalNorm :=
    { normId := "Отчет", actMeta := testAct "ФЗ" .fzOrCode, scope := .federalArt71,
      branch := .nkRF, normClass := .procedural, definitionScope := "отчетность",
      premise := .tt, effect := .obligatory "Плательщик" "ПодатьОтчет" (some 1) }
  let d := ValidDate.mk! 2026 2 15
  let selfOk := match proveNonWorsening [nA, nB] [nA, nB] d with | .nonWorsening => true | _ => false
  let obligBad := match proveNonWorsening [] [nObl] d with | .worsening _ => true | _ => false
  let taxBad := match proveNonWorsening [] [nA] d with | .worsening _ => true | _ => false
  selfOk && obligBad && taxBad

-- 13.4. Пороги НК РФ 2026 (20 / 272.5 / 490.5 млн ₽ ± 1 коп., 30М и 100М, календарь НДС)
#guard
  let d := ValidDate.mk! 2026 2 15
  let winRate (rev : Int) : Option Nat :=
    let env := FactEnv.ofLists [("режимУСН", true), ("выбранПонижНДС", true), ("подакциз", false)]
      [("доходПредГод", rev), ("доходТекГод", rev)]
    (winningNorms nkrfBase2026 d env).findSome? (fun n =>
      match n.effect with | .taxRate _ r => some r | _ => none)
  let noBan100M :=
    let env := FactEnv.ofLists [("режимУСН", true), ("выбранПонижНДС", true), ("подакциз", false)]
      [("доходПредГод", 10_000_000_000), ("доходТекГод", 10_000_000_000)]
    !(winningNorms nkrfBase2026 d env).any (fun n => match n.effect with | .forbidden _ _ => true | _ => false)
  winRate 2_000_000_000 = some 0 &&
  winRate 2_000_000_001 = some 500 &&
  winRate 3_000_000_000 = some 500 &&
  winRate 10_000_000_000 = some 500 &&
  winRate 27_250_000_000 = some 500 &&
  winRate 27_250_000_001 = some 700 &&
  winRate 49_050_000_000 = some 700 &&
  winRate 49_050_000_001 = none &&
  noBan100M

#guard
  let msDec : List MonthlyBizInput :=
    (List.range 11).map (fun _ => { grossRevenueKop := 0 }) ++ [{ grossRevenueKop := 2_000_000_100 }]
  let rDec := calcBusinessMonthly { year := .y2026, usnObj := .income6, vatChoice := .reduced5_7, prevYearIncomeKop := 0, months := msDec }
  let msNovDec : List MonthlyBizInput :=
    (List.range 10).map (fun _ => { grossRevenueKop := 0 }) ++
    [{ grossRevenueKop := 2_000_000_100 }, { grossRevenueKop := 10_500_000 }]
  let rNovDec := calcBusinessMonthly { year := .y2026, usnObj := .income6, vatChoice := .reduced5_7, prevYearIncomeKop := 0, priceMode := .vatIncluded, months := msNovDec }
  rDec.vatPayableRub = 0 && rNovDec.vatPayableRub = 5_000

-- 13.5. ПП № 2330 (равенство ступеней, индивидуальные доходы 8 МРОТ, закрытый вклад) и ПП № 761 (площадь + факт. расходы)
#guard (calcCurrentUniversalBenefit { cashierFamily2026 4_000_000 0 with adultIncomesAnnualKop := some [24_000_000, 24_000_000] }).eligible = true
#guard (calcCurrentUniversalBenefit { cashierFamily2026 4_000_000 0 with adultIncomesAnnualKop := some [48_000_000, 0] }).denial = .belowMinMrotRule
#guard exactHousing761Kop 1_800_000 2200 7_575_600 7_475_600 { standardProp761 with areaPerPersonTenthsM2 := 181 } = 177_078

end RFLaw.Tests
