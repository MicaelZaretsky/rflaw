/-
  RFLaw.VerifiedBills — Законопроекты с прямыми ядровыми доказательствами Lean 4 (`0 sorry`,
  `0 native_decide`, без доверия внешнему SMT-решателю `Z3`):
  1. `nkrfBase2026_kernelConsistent` — действующий блок УСН + НДС 2026 г. непротиворечив для всех `env`.
  2. `nkrfDraft2026_kernelRefuted` — законопроект с дефектами конструктивно опровергнут ядром Lean.
  3. `nkrfRepaired2026_kernelConsistent` — автоматически исправленный пакет поправок доказанно
     непротиворечив сразу для всех налогоплательщиков `∀ env : FactEnv`.
  4. `deadSubsidyNorm_kernelUnreachable` — недостижимость «мёртвой» проектной нормы доказана ядром.
-/

import RFLaw.NormLogic.BillRepair
import RFLaw.NKRF.USN_NDS

namespace RFLaw.VerifiedBills
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket.Amendments
open RFLaw.NormLogic
open RFLaw.NKRF

private def act425 (reg : EntryRegime := .taxWorseningArt5 .quarter) : ActMetadata :=
  { actId := "425-ФЗ", kind := .fzOrCode, regime := reg,
    adoptedDate := ValidDate.mk! 2025 11 28,
    publishedDate := some (ValidDate.mk! 2025 11 28),
    declaredEffective := some (ValidDate.mk! 2026 1 1),
    eoOrder := 17 }

private def actDraft26 : ActMetadata :=
  { actId := "Проект-Поправка-2026", kind := .fzOrCode, regime := .taxWorseningArt5 .quarter,
    adoptedDate := ValidDate.mk! 2025 11 28,
    publishedDate := some (ValidDate.mk! 2025 11 28),
    declaredEffective := some (ValidDate.mk! 2026 1 1),
    eoOrder := 17 }

def nkrfBase2026 : List LegalNorm :=
  let capEx : Int := cfg2026.vatExemptCapKop
  let cap5 : Int := cfg2026.vat5ThresholdKop
  let capUsn : Int := cfg2026.usnIncomeCapKop
  [ { normId := "НК-145-освоб-2026", actMeta := act425, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН")
        (.and (.intCmp "доходПредГод" .le capEx) (.intCmp "доходТекГод" .le capEx)),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 0 },
    { normId := "НК-164-п8-ставка5-2026", actMeta := act425, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "выбранПонижНДС")
        (.and (.or (.intCmp "доходПредГод" .gt capEx) (.intCmp "доходТекГод" .gt capEx))
              (.and (.intCmp "доходПредГод" .le cap5) (.intCmp "доходТекГод" .le cap5)))),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 500 },
    { normId := "НК-164-п8-ставка7-2026", actMeta := act425, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "выбранПонижНДС")
        (.and (.or (.intCmp "доходПредГод" .gt cap5) (.intCmp "доходТекГод" .gt cap5))
              (.intCmp "доходТекГод" .le capUsn))),
      exceptions := [.bVar "подакциз"],
      effect := .taxRate "УСН_НДС" 700 },
    { normId := "НК-346.13-лимит-УСН", actMeta := act425 (.taxWorseningArt5 .year), scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.26.2_НК_РФ",
      premise := .and (.bVar "режимУСН") (.intCmp "доходТекГод" .gt capUsn),
      effect := .forbidden "НалогоплательщикУСН" "ПрименятьУСН" } ]

def deadSubsidyNorm : LegalNorm :=
  { normId := "Проект-Мертвая-Норма",
    actMeta := { actId := "Проект-Субсидия", kind := .fzOrCode, regime := .generalFz5,
                 adoptedDate := ValidDate.mk! 2025 12 10,
                 publishedDate := some (ValidDate.mk! 2025 12 10),
                 declaredEffective := some (ValidDate.mk! 2025 12 20), eoOrder := 1 },
    scope := .federalArt71, branch := .nkRF, normClass := .substantiveCalc,
    definitionScope := "субсидии",
    premise := .and (.intCmp "доходТекГод" .gt 5_000_000_000) (.intCmp "доходТекГод" .le 2_000_000_000),
    effect := .citizenRight "НалогоплательщикУСН" "ПолучитьСубсидию" }

def nkrfDraftOps : List BillOp :=
  [ .addNorm {
      normId := "Проект-ФЗ-Общепит-НДС0", actMeta := actDraft26, scope := .federalArt71,
      branch := .nkRF, normClass := .substantiveCalc, definitionScope := "гл.21_НК_РФ",
      premise := .and (.bVar "режимУСН") (.and (.bVar "отрасльОбщепит")
        (.and (.intCmp "доходПредГод" .gt (cfg2026.vatExemptCapKop : Int))
              (.intCmp "доходПредГод" .le (cfg2026.vat5ThresholdKop : Int)))),
      effect := .taxRate "УСН_НДС" 0 },
    .addNorm {
      normId := "ФОИВ-Регламент-ПриемДекл",
      actMeta := { actId := "Приказ-ФНС-101", kind := .foivOrder, regime := .generalFz5,
                   adoptedDate := ValidDate.mk! 2026 2 1,
                   publishedDate := some (ValidDate.mk! 2026 2 1),
                   minyustRegNo := some "90101",
                   declaredEffective := some (ValidDate.mk! 2026 2 11), eoOrder := 5 },
      scope := .federalArt71, branch := .foivOrder, normClass := .procedural,
      definitionScope := "регламент_ФНС",
      premise := .and (.bVar "режимУСН") (.bVar "электроннаяСдача"),
      effect := .obligatory "ИнспекцияФНС" "ПринятьДекларациюУСН" (some 10) },
    .addNorm {
      normId := "ФОИВ-Ограничение-ЭЦП",
      actMeta := { actId := "Приказ-ФНС-102", kind := .foivOrder, regime := .generalFz5,
                   adoptedDate := ValidDate.mk! 2026 2 1,
                   publishedDate := some (ValidDate.mk! 2026 2 1),
                   minyustRegNo := some "90102",
                   declaredEffective := some (ValidDate.mk! 2026 2 11), eoOrder := 5 },
      scope := .federalArt71, branch := .foivOrder, normClass := .procedural,
      definitionScope := "регламент_ФНС",
      premise := .and (.bVar "режимУСН") (.not (.bVar "эцпПодтверждена")),
      effect := .forbidden "ИнспекцияФНС" "ПринятьДекларациюУСН" },
    .addNorm deadSubsidyNorm,
    .addNorm {
      normId := "НК-ст427-БланкетОКВЭД", actMeta := act425 (.taxWorseningArt5 .year),
      scope := .federalArt71, branch := .nkRF, normClass := .substantiveCalc,
      definitionScope := "гл.34_НК_РФ",
      premise := .and (.bVar "статусМСП") (.intCmp "доляПрофильнойВыручки" .ge 7000),
      effect := .citizenRight "СубъектМСП" "ПрименятьТариф15",
      references := [{ targetNormId := "ФОИВ-ПереченьОКВЭД-Задержка", astKind := .liveDisposition }] },
    .addNorm {
      normId := "ФОИВ-ПереченьОКВЭД-Задержка",
      actMeta := { actId := "ПП-Перечень-ОКВЭД", kind := .foivOrder, regime := .generalFz5,
                   adoptedDate := ValidDate.mk! 2025 12 10,
                   publishedDate := some (ValidDate.mk! 2026 2 20),
                   minyustRegNo := some "90555",
                   declaredEffective := some (ValidDate.mk! 2026 3 2), eoOrder := 12 },
      scope := .federalArt71, branch := .foivOrder, normClass := .organizational,
      definitionScope := "гл.34_перечень",
      premise := .tt,
      effect := .citizenRight "ПравительствоРФ" "УтвердитьПереченьОКВЭД" } ]

def nkrfDraft2026 : List LegalNorm :=
  applyBill nkrfBase2026 nkrfDraftOps

def nkrfRepairedPlan2026 : List RepairAction :=
  [ .removeDeadNorm "Проект-Мертвая-Норма",
    .alignEntryDate "НК-ст427-БланкетОКВЭД" (ValidDate.mk! 2026 3 2),
    .addLexSpecialis "Проект-ФЗ-Общепит-НДС0" "НК-164-п8-ставка5-2026",
    .addLexSpecialis "Проект-ФЗ-Общепит-НДС0" "НК-164-п8-ставка7-2026",
    .addLexSpecialis "ФОИВ-Ограничение-ЭЦП" "ФОИВ-Регламент-ПриемДекл" ]

def nkrfRepaired2026 : List LegalNorm :=
  applyRepairPlan nkrfDraft2026 nkrfRepairedPlan2026

/-- Прямая ядровая теорема: базовый блок НК РФ 2026 г. непротиворечив для ВСЕХ `env : FactEnv`. -/
theorem nkrfBase2026_kernelConsistent :
    CorpusConsistentOn nkrfBase2026 (ValidDate.mk! 2026 2 15) :=
  proveCorpusConsistent_sound nkrfBase2026 (ValidDate.mk! 2026 2 15) (by decide)

/-- Прямая ядровая теорема: неотредактированный законопроект конструктивно опровергнут ядром Lean. -/
theorem nkrfDraft2026_kernelRefuted :
    ¬ CorpusConsistentOn nkrfDraft2026 (ValidDate.mk! 2026 2 15) := by
  have hFalse : isCorpusConsistentDec nkrfDraft2026 (ValidDate.mk! 2026 2 15) = false := by decide
  unfold isCorpusConsistentDec at hFalse
  cases hP : proveCorpusConsistent nkrfDraft2026 (ValidDate.mk! 2026 2 15) with
  | consistent => simp [hP] at hFalse
  | conflict wit c => exact proveCorpusConsistent_witness_refutes _ _ wit c hP

/-- Прямая ядровая теорема: исправленный законопроект с бланкетом непротиворечив на 10.03.2026 для ВСЕХ `env`. -/
theorem nkrfRepaired2026_kernelConsistent :
    CorpusConsistentOn nkrfRepaired2026 (ValidDate.mk! 2026 3 10) :=
  proveCorpusConsistent_sound nkrfRepaired2026 (ValidDate.mk! 2026 3 10) (by decide)

/-- Прямая ядровая теорема: проектная норма с пустым интервалом недостижима при любых фактах. -/
theorem deadSubsidyNorm_kernelUnreachable :
    ∀ env : FactEnv, isTriggered deadSubsidyNorm (ValidDate.mk! 2026 2 15) env = false :=
  isNormDeadDec_sound deadSubsidyNorm (ValidDate.mk! 2026 2 15) (by decide)

end RFLaw.VerifiedBills