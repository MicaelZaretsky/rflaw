# Changelog

## v2.0.1 — Independent Audit Hardening: All 5 Priority Queues Fixed (`126 → 132` Theorems, `52 000 / 52 000` Oracle Checks) (2026-11-27)

Исправлены все 5 очередей замечаний независимого 10-страничного технического аудита (`0 sorryAx`, `0 Lean.ofReduceBool`, `27/27` убитых мутаций):
1. **Сертификаты и коллизии (`Consistency.lean`, `CompleteProver.lean`, `DSL.lean`, `Certificate.lean`):**
   - Проверка уникальности `normId` на входе парсера `.rflaw` и обнаружение дублей ID в коллизиях; обнаружение циклов приоритета `A ≻ B ≻ C ≻ A` (`PRIORITY_CYCLE`, теорема `priorityCycle_refutes_consistency`).
   - Усилен `verifyCert` (`verifyCert_no_conflicting_winner`): сертификат невозможен при конкурирующем равносильном или `.hart`-победителе; введена строгая полнота фактов `ExplicitEnv` (`CERT_INCOMPLETE_FACTS` вместо молчаливого `false`/`0`).
2. **Налоговый корпус и 52 000 оракул (`VerifiedBills.lean`, `AmendmentImpact.lean`, `TemporalAmendmentImpact.lean`, `corpora*`, `nkrf_oracle.py`):**
   - Исправлена ошибка десятичного разряда `2_725_000_000 → 27_250_000_000` (`272.5 млн ₽`) и `4_905_000_000 → 49_050_000_000` (`490.5 млн ₽`) в Lean и во всех 9 `.rflaw`-корпусах (`30 млн` и `100 млн ₽` строго дают `5%` НДС без ложного запрета УСН).
   - `nkrf_oracle.py` обновлён под актуальные протоколы `BIZ_V2`/`NPD_V2`/`NDFL`/`HYST`: **`52 000 / 52 000`** проверок с **`0` `UNKNOWN_CMD`** и **`0` расхождений** (плюс явный учёт `ndfl_zero_month_carry_cases`).
3. **Пособия ПП № 2330 / 81-ФЗ и субсидии ЖКХ ПП № 761 (`UniversalBenefit.lean`, `HousingSubsidy761.lean`, `benchmark_pp761_exact_89.py`):**
   - Заменены граничные сравнения `>=` → `>` на ступенях `50%/75%/100%` (равенство `100%` и `120%` ПМ теперь даёт ровно `75%` и `100%`, теорема `universalBenefit_equality_steps`), добавлены опциональный по-взрослый ценз 8 МРОТ и исключение закрытого ≥6 мес. вклада.
   - Убрано неправомерное обнуление ПП № 761 при превышении региональной нормы площади (`18.1` vs `18.0 м²`, теорема `housing761_area_exceed_not_disqualifying`), добавлен потолок фактических расходов ЖКУ по п. 27 (`actualJkuKop`), исправлена документация достаточности (`→`) и неубывания; `benchmark_pp761_exact_89.py` явно разделяет сырую базовую таблицу (`0/89`) и стресс-тест активной субсидии (`84/89 → 89/89`).
4. **Даты `5-ФЗ` / `247-ФЗ`, `worsensOutcome` и `auditPP96v2` (`Temporal.lean`, `AmendmentImpact.lean`, `Consistency.lean`):**
   - `5-ФЗ ст. 6` использует `addDays pub 11` (`2025-01-01 → 2025-01-12`); `247-ФЗ ст. 3` разделяет floor ожидания и календарное окно `1 марта / 1 сентября` (`mandatory247_effectiveIsWindow`).
   - `worsensOutcome` стал рефлексивен (`worsensOutcome_self`) и ловит новые `.obligatory` и положительные `.taxRate` при пустом старом корпусе; `auditPP96v2` проверяет семантическую тавтологичность посылок (`tt ∨ Q`, `P ∨ ¬P`).
5. **Синхронизация стека:** `132` теоремы в `Audit.lean` (`#print axioms`), `RFLaw Studio v2.0.1`, `paper/rflaw_v2_arxiv.tex`, `reproduce_all.py`, `ci.yml`, `audit_project.py`.

## v2.0.0 — Exact PP 761, SOZD-16 & CrossGraph, Forever Bitemporal Diff ∀d≥d₀, arXiv Paper & 4 Monographs (2026-11-27)

### Научно-математический прорыв (`105 → 126` теорем, `0 sorryAx`, `0 ofReduceBool`)
- **Рубеж 1 (`RFLaw.Social.HousingSubsidy761`, 7 теорем):** точная кусочно-квадратичная модель жилищной субсидии ПП РФ № 761 (`K = Y / ПМ`, имущественный норматив площади, судебный долг ЖКУ за 3 года по ч. 5 ст. 159 ЖК РФ). Доказано удвоение маржинального изъятия до `2×МДД` (`19.9%–43.9%`) у порога ПМ и разрушение наивной 50%-ной реформы в **84 из 89 субъектов РФ** (`benchmark_pp761_exact_89.py`), а также точная алгебраическая граница возврата к `89/89` монотонности.
- **Рубеж 2 (`RFLaw.Blanket.CrossGraph` + `SOZD-16`, 7 теорем):** межотраслевой граф бланкетных зависимостей, поиск циклов (`selfLoop_implies_hasCycle`), транзитивное заражение (`dangling_in_cascadeAffected`, `cascadeAffected_closed_backward`) и инвариантность разбиения омнибусов (`omnibus_split_preserves_dangling`). Реализован 16-корпусный бенчмарк `tools_and_data/corpora_sozd/01..16.rflaw` (40 норм: 12 чистых, 3 коллизии, каскад `3 → 5`).
- **Рубеж 3 (`RFLaw.NormLogic.TemporalAmendmentImpact`, 7 теорем):** произведение конечных абстракций `snapDate × snapEnvFor` переносит верификацию поправок на всю бесконечную будущую ось `∀ d ≥ d₀` (`ForeverNonWorsening`, `ForeverEquiv`). Команда `TEMPORAL_SEMANTIC_DIFF` и корпус `nkrf_timebomb_2027.rflaw` разоблачают отложенные «законодательные бомбы» (срабатывающие `2027-01-01`), полностью невидимые точечному диффу на `2026-02-15`.
- **Мутационная стойкость (`M01–M27`):** **`27 / 27` убитых мутаций (`100.0%`)** (`v20_mutation_report.json`), все исходники проверены по SHA-256.
- **Статья arXiv и 4 научные монографии-эссе:** `paper/rflaw_v2_arxiv.tex` + `paper/references.bib` + `paper/reproduce_all.py` (`v20_paper_tables.json`), а также 4 больших технических эссе с самокритикой (`17_Эссе_1...` – `20_Эссе_4...`).
- **Веб-студия `RFLaw Studio v2.0`:** `POST /api/temporal_semantic_diff`, галочка `∀ d ≥ d₀` в кабинете ОРВ, обновление карточек Pro-режима до `126` теорем и `27` мутаций, автономный `docs/index.html`.

## v1.0.0 — Compositional Stability, Semantic Diff, 89 Regions & GitHub Pages (2026-11-26)

### Научно-математический прорыв (`91 → 105` теорем, `0 sorryAx`, `0 ofReduceBool`)
- **`RFLaw.Mechanism.JointTaxBenefit` (8 теорем):** формально решена проблема композиционной хрупкости (НДФЛ 13% + ПП РФ № 2330 + жилищная субсидия ПП РФ № 761). Доказаны контрпример распада монотонности (`individual_monotone_not_joint_monotone`), общая теорема портфельной стабильности (`joint_tax_benefit_monotone`), граница мотивации к труду (`joint_work_incentive_floor`), бюджетный потолок (`seamless_extra_cost_bounded`), тройной обрыв РФ 2026 года (`russian_triple_trap_2026`, потеря `> 18 000 ₽/мес` на `+100 ₽`) и монотонность совместной реформы (`joint_russian_reform_2026_monotone`).
- **`RFLaw.NormLogic.AmendmentImpact` (6 теорем):** ядровый полный семантический дифф редакций законов: проверка конституционного запрета ухудшения положения налогоплательщика/гражданина (`proveNonWorsening_sound`, ст. 55 ч. 2 Конституции РФ / ст. 5 НК РФ) и верифицированный правовой рефакторинг (`proveCorpusEquiv_sound`) с конструктивными свидетелями опровержения (`nkrf_hike_proven_worsening`).
- **Мутационная стойкость:** добавлены `M18–M21`, результат **`21 / 21` убитых мутаций (`100.0%`)**.
- **Бенчмарк по всем `89 / 89` субъектам РФ:** `tools_and_data/data/regions_ru_2026.json` + `tools_and_data/benchmark_89_regions.py` подтверждают «ловушку бедности» (`181 776 – 574 176 ₽/год`) и `100%` монотонность совместной реформы во всех регионах.

### Веб-студия `RFLaw Studio v1.0`, API и GitHub Pages
- Новые нативные команды `rf_cli`: `JOINT_CHECK` и `SEMANTIC_DIFF`; новые HTTP API: `POST /api/orv_custom` и `POST /api/semantic_diff`.
- Вкладка **«Тройной (+ЖКХ)»** и поиск по всем **89 субъектам РФ** в разделе «Семья и пособия».
- Проверка произвольного акта/приказа в «Щите от отказа», Pro-конструктор ставок в «Бизнесе», вкладка «Дифф поправок (ст. 5 НК)» + редактор `.rflaw` в «Кабинете ОРВ», 6 ключевых карточек (`105` теорем) в «Математике и Lean 4».
- Полностью интерактивный автономный расчёт в браузере (`IS_DEMO`) и автопубликация `docs/index.html` через `.github/workflows/pages.yml`.

## v0.9.0 — GitHub Open-Source MVP Release (2026-11-26)

### Добавлено и переработано для open-source переиспользования
- Кроссплатформенная поддержка `rf_cli` / `rf_cli.exe` и `lake` / `lake.exe` (Windows, Linux, macOS).
- Опциональный `import z3` в `consistency_solver.py`: ядро MVP, веб-сервер `citizen_shield_app.py` и CLI-примеры работают на чистом Python stdlib.
- Поднят `version = "0.9.0"` в `lean_rf/lakefile.toml`.
- Модульный Zero-CDN веб-интерфейс `RFLaw Studio` (`tools_and_data/ui/`) со светлой/тёмной темой:
  - Простой человеческий режим по умолчанию («1 главный фокус», график вкладов ПП № 2330, «Щит» на живых жизненных ситуациях, радар УСН/НПД, кабинет ОРВ).
  - Переключатель **«Режим Pro»** с каталогом всех **91 теоремы Lean 4** (`GET /api/math`), шпаргалкой синтаксиса Lean, индексацией аксиом (`#print axioms`), отчётом **17/17 мутаций**, живыми расчётами `EMTR` и алгеброй трилеммы.
- Инфраструктура GitHub: `LICENSE` (MIT), `.gitignore`, `requirements.txt`, `CONTRIBUTING.md`, GitHub Actions CI (`.github/workflows/ci.yml`).
- Примеры переиспользования: `examples/api_quickstart.py` и `examples/custom_bill_sample.rflaw`.
- Все пути в `*.md` и `audit_project.py` очищены от локальных `C:/Users/...` и переведены на портативные относительные ссылки.

## v0.5 (`RFLaw v5`)
- Модуль социального механизм-дизайна `RFLaw.Social.UniversalBenefit` (`6` теорем о «ловушке бедности» и «обрыве вкладов» ПП № 2330).
- Веб-MVP «Правовой Щит Гражданина» (`91` теорема, `17/17` убитых мутаций, `11/11` кейсов ФНС).

## v0.4 (`RFLaw v4`)
- Теория налоговой трилеммы `RFLaw.Mechanism.TaxTrilemma` (`8` теорем) и сертификаты Карри–Ховарда `RFLaw.ProofCarrying.Certificate` (`5` теорем).

## v0.3 (`RFLaw v3`)
- Полный решатель `CompleteProver`, битемпоральность `Bitemporal` и автосинтезатор правок `BillRepair`.

## v0.2 (`RFLaw v2`)
- Базовое верифицируемое ядро: `ValidDate`, 5 темпоральных шлюзов РФ, иерархия НПА (`ПКС № 13-П`, ст. 73), 3-значная логика Клини и DSL `.rflaw`.
