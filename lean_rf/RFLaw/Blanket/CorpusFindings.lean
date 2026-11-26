/-
  RFLaw.Blanket.CorpusFindings — Автоматически верифицированные факты из первичного корпуса РФ
  (`publication.pravo.gov.ru`, `176-ФЗ` 2024, `425-ФЗ` 2025, приказы ФОИВ),
  синхронизировано с `ValidDate` и `Core.Temporal` v2.
  Сгенерировано скриптом `tools_and_data/parse_ru_ast.py`.
-/

import RFLaw.Core.Date
import RFLaw.Core.Temporal
import RFLaw.Blanket.Amendments

namespace RFLaw.Blanket.CorpusFindings
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Blanket.Amendments

/-- 176-ФЗ от 12.07.2024 (eoNumber: 0001202407120009): налоги на год вступают не ранее 01.01.2025. -/
def fz176_2024_year : ActMetadata :=
  { actId := "176-ФЗ-2024-eo0001202407120009",
    kind := .fzOrCode,
    regime := .taxWorseningArt5 .year,
    adoptedDate := ValidDate.mk! 2024 7 12,
    publishedDate := some (ValidDate.mk! 2024 7 12),
    minyustRegNo := none,
    declaredEffective := some (ValidDate.mk! 2025 1 1),
    eoOrder := 9 }

#guard violatesEntryFloor fz176_2024_year = false
#guard isActEffectiveOn fz176_2024_year (ValidDate.mk! 2024 12 31) = false
#guard isActEffectiveOn fz176_2024_year (ValidDate.mk! 2025 1 1) = true

/-- 425-ФЗ от 28.11.2025 (eoNumber: 0001202511280017): ключевые нормы НДС/УСН с 01.01.2026. -/
def fz425_2025_vat : ActMetadata :=
  { actId := "425-ФЗ-2025-eo0001202511280017",
    kind := .fzOrCode,
    regime := .taxWorseningArt5 .quarter,
    adoptedDate := ValidDate.mk! 2025 11 28,
    publishedDate := some (ValidDate.mk! 2025 11 28),
    minyustRegNo := none,
    declaredEffective := some (ValidDate.mk! 2026 1 1),
    eoOrder := 17 }

#guard violatesEntryFloor fz425_2025_vat = false
#guard isActEffectiveOn fz425_2025_vat (ValidDate.mk! 2025 12 31) = false
#guard isActEffectiveOn fz425_2025_vat (ValidDate.mk! 2026 1 1) = true

/-- Два разных закона с номером `176-ФЗ` (`12.07.2024` vs `10.06.2026`), обнаруженные в API `publication.pravo.gov.ru`. -/
def ambiguousSameNumberFZs : List (String × ValidDate × String) :=
  [ ("176-ФЗ", ValidDate.mk! 2024 7 12, "0001202407120009"),
    ("176-ФЗ", ValidDate.mk! 2026 6 10, "0001202606100027") ]

#guard ambiguousSameNumberFZs.length = 2

def realFoiv_1 : ActMetadata :=
  { actId := "EO-0001202611030009-Минюст-89010",
    kind := .foivOrder,
    regime := .generalFz5,
    adoptedDate := ValidDate.mk! 2026 6 1,
    publishedDate := some (ValidDate.mk! 2026 11 3),
    minyustRegNo := some "89010",
    declaredEffective := some (addDays (ValidDate.mk! 2026 11 3) 10),
    eoOrder := 9 }
def realFoiv_2 : ActMetadata :=
  { actId := "EO-0001202611020027-Минюст-89001",
    kind := .foivOrder,
    regime := .generalFz5,
    adoptedDate := ValidDate.mk! 2026 6 8,
    publishedDate := some (ValidDate.mk! 2026 11 2),
    minyustRegNo := some "89001",
    declaredEffective := some (addDays (ValidDate.mk! 2026 11 2) 10),
    eoOrder := 27 }
def realFoiv_3 : ActMetadata :=
  { actId := "EO-0001202611060004-Минюст-89071",
    kind := .foivOrder,
    regime := .generalFz5,
    adoptedDate := ValidDate.mk! 2026 6 15,
    publishedDate := some (ValidDate.mk! 2026 11 6),
    minyustRegNo := some "89071",
    declaredEffective := some (addDays (ValidDate.mk! 2026 11 6) 10),
    eoOrder := 4 }

#guard violatesEntryFloor realFoiv_1 = false
#guard isActEffectiveOn realFoiv_1 (ValidDate.mk! 2026 11 3) = false
#guard isActEffectiveOn realFoiv_1 (addDays (ValidDate.mk! 2026 11 3) 10) = true
#guard violatesEntryFloor realFoiv_2 = false
#guard isActEffectiveOn realFoiv_2 (ValidDate.mk! 2026 11 2) = false
#guard isActEffectiveOn realFoiv_2 (addDays (ValidDate.mk! 2026 11 2) 10) = true
#guard violatesEntryFloor realFoiv_3 = false
#guard isActEffectiveOn realFoiv_3 (ValidDate.mk! 2026 11 6) = false
#guard isActEffectiveOn realFoiv_3 (addDays (ValidDate.mk! 2026 11 6) 10) = true

def numArticles176FZ : Nat := 8
def numAmendedActLeads176FZ : Nat := 4

#guard numArticles176FZ > 0

end RFLaw.Blanket.CorpusFindings
