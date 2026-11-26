# Changelog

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
