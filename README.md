# RFLaw (`v1.0.0`) — Доказательное право, механизм-дизайн и «Правовой Щит Гражданина» на Lean 4

> **Live Interactive Demo (GitHub Pages):** https://micaelzaretsky.github.io/rflaw/
>
> **English Summary:** **RFLaw** is an open-source, machine-verified legal & fiscal engineering framework for Russian law built in **Lean 4.24.0 (`stdlib`-only, no `Mathlib`)** with a zero-CDN interactive web studio (`RFLaw Studio v1.0`). It proves **105 universal theorems** across **17 modules** (`0 sorryAx`, `0 Lean.ofReduceBool`, **21/21** real source mutations killed, **89/89** Russian federal subjects benchmarked, **11/11** golden tax oracle checks) covering constitutional act hierarchy, 5 temporal entry regimes, Curry–Howard proof-carrying legal certificates, **compositional tax+benefit+housing stability (`JointTaxBenefit`)**, **kernel-verified semantic diff & non-worsening (`AmendmentImpact`, Art. 55(2) Const. / Art. 5(2) Tax Code)**, tax mechanism design (`TaxTrilemma`), and a complete cellular solver + minimal-patch repair engine (`CompleteProver` + `BillRepair`) for Russian `.rflaw` legal DSL specs.
> See [`16_Прорыв_RFLaw_v1_0_Композиционная_Теория_и_Семантический_Дифф.md`](16_Прорыв_RFLaw_v1_0_Композиционная_Теория_и_Семантический_Дифф.md), [`examples/api_quickstart.py`](examples/api_quickstart.py), and [`CONTRIBUTING.md`](CONTRIBUTING.md).

---

## Зачем этот проект

Законы в цифровой эпохе часто проверяются «на глазок» или десятком ручных примеров. Из-за этого в реальное право просачиваются **скрытые обрывы (cliffs)**, **мёртвые бланкетные нормы** и **внутренние противоречия**:
- премия **`+100 ₽/мес`** лишает семью с детьми Единого пособия (`−219 252 ₽/год`, [UniversalBenefit.lean](lean_rf/RFLaw/Social/UniversalBenefit.lean));
- лишние **`100 ₽` процентов по вкладу** сверх `1 ПМ` (`18 939 ₽`) обнуляют пособие полностью (`−220 452 ₽/год`);
- лишний **`1 ₽` выручки** сверх `20 млн ₽` по 425-ФЗ включает 5% НДС на весь оборот (`1 000 000 ₽`, [TaxTrilemma.lean](lean_rf/RFLaw/Mechanism/TaxTrilemma.lean)), создавая колоссальный стимул к дроблению бизнеса;
- ведомства применяют приказы ФОИВ без регистрации Минюста или задним числом (`Temporal.lean`), а законопроекты принимаются с внутренними коллизиями.

**RFLaw v1.0.0** превращает проверку этих свойств из спора мнений в **машинную теорему Lean 4** и живой веб-инструмент для граждан, юристов, предпринимателей и разработчиков законодательства.

| Метрика доверия (`v1.0.0`) | Значение | Где проверить |
| --- | --- | --- |
| **Доказанные теоремы Lean 4.24.0** | **`105` универсальных теорем** (`17` модулей, `0 sorryAx`, `0 ofReduceBool`) | [`lean_rf/RFLaw/Audit.lean`](lean_rf/RFLaw/Audit.lean), [`axioms_v10_audit.log`](tools_and_data/results/axioms_v10_audit.log) |
| **Мутационное тестирование исходников** | **`21 / 21` убито (`100.0%`)** | [`tools_and_data/mutation_test.py`](tools_and_data/mutation_test.py), [`v10_mutation_report.json`](tools_and_data/results/v10_mutation_report.json) |
| **Масштабный бенчмарк субъектов РФ** | **`89 / 89` субъектов РФ** (тройная реформа `100%` монотонна) | [`tools_and_data/benchmark_89_regions.py`](tools_and_data/benchmark_89_regions.py), [`v10_89_regions_report.json`](tools_and_data/results/v10_89_regions_report.json) |
| **Эталонные расчёты ФНС / налогов** | **`11 / 11` пройдено** + 52 000 дифф-проверок | [`tools_and_data/golden_fns_verify.py`](tools_and_data/golden_fns_verify.py), [`v2_golden_fns.json`](tools_and_data/results/v2_golden_fns.json) |
| **Веб-студия + Режим Pro + Pages** | `Zero-CDN` UI, интерактивный GitHub Pages, `0` обязательных pip-пакетов | [`tools_and_data/citizen_shield_app.py`](tools_and_data/citizen_shield_app.py), [`docs/index.html`](docs/index.html) |
| **Лицензия** | `MIT` | [`LICENSE`](LICENSE) |

---

## Быстрый старт за 30 секунд

### Требования
- **Lean 4.24.0** ([`lean-toolchain`](lean_rf/lean-toolchain)) через `elan` — для сборки нативного движка `rf_cli` (на `Mathlib` зависимостей нет, сборка занимает ~1–2 мин).
- **Python 3.10+** (ядро MVP работает на чистом `stdlib`; пакет `z3-solver` из [`requirements.txt`](requirements.txt) нужен только как дополнительный оракул в `consistency_solver.py`).
- **Node.js** (опционально, для проверки синтаксиса UI `node --check tools_and_data/ui/app.js`).

### Сборка и запуск

**Linux / macOS:**
```bash
cd lean_rf && lake build && cd ..
python3 tools_and_data/citizen_shield_app.py --port 8765
```

**Windows (PowerShell):**
```powershell
cd lean_rf; lake build; cd ..
python tools_and_data/citizen_shield_app.py --port 8765
```
Откройте в браузере `127.0.0.1:8765`.
- По умолчанию открывается **простой режим** для человека (обзор обрывов, симулятор семьи и вкладов ПП № 2330, проверка отказа/штрафа с готовым письмом, радар УСН/НПД, кабинет ОРВ).
- Неброская кнопка **`Режим Pro`** внизу левого меню включает полный каталог **105 теорем**, шпаргалку синтаксиса Lean 4, аудит аксиом, песочницу ставок, редактор `.rflaw` и отчёт **21 мутационной атаки**.
- Без запуска сервера можно сразу открыть интерактивный статический снимок для GitHub Pages: [`docs/index.html`](docs/index.html) (или [`tools_and_data/results/citizen_shield_demo.html`](tools_and_data/results/citizen_shield_demo.html)).

---

## 4 способа переиспользовать RFLaw в других проектах

1. **Как пакетную утилиту / движок в любом языке (`rf_cli batch`)**
   - Нативный бинарник принимает табулированные команды (`SOCIAL_CHECK`, `JOINT_CHECK`, `SEMANTIC_DIFF`, `SEAMLESS_VS_CLIFF`, `CHECK_ENTRY`, `PRODUCE_CERT`, `PROVE_CONSISTENT`, `SYNTH_REPAIR`, `BIZ_V2`, `NPD_V2`) через `stdin`.
   - Готовый рабочий пример на чистом Python без сторонних библиотек: [`examples/api_quickstart.py`](examples/api_quickstart.py).
2. **Как локальный HTTP JSON API**
   - `GET /api/math` — полный индекс 105 теорем Lean 4 и мутационного аудита (21/21).
   - `POST /api/social`, `/api/shield`, `/api/biz`, `/api/orv`, `/api/orv_diff`, `/api/orv_custom`, `/api/semantic_diff` — вычисления, семантический дифф и сертификаты из скомпилированного ядра Lean.
3. **Как библиотеку Lean 4 (`import RFLaw`)**
   - Модули `JointTaxBenefit`, `AmendmentImpact`, `TaxTrilemma`, `UniversalBenefit`, `Certificate`, `CompleteProver`, `BillRepair`, `Temporal`, `Bitemporal`, `Hierarchy` подключаются напрямую в смежных проектах формального права и механизм-дизайна.
4. **Как декларативный русский DSL `.rflaw` для законопроектов и ОРВ**
   - Скопируйте [`examples/custom_bill_sample.rflaw`](examples/custom_bill_sample.rflaw) или пакеты из [`tools_and_data/corpora/`](tools_and_data/corpora/nkrf_usn_nds_draft.rflaw) и прогоните их через `CompleteProver + BillRepair`.

---

## Границы формализации (честно о пределах)

В духе школы `LegalLean` система **запрещает** алгоритмам подменять живого судью там, где норма содержит оценочное понятие (*«открытая текстура» Харта*: `ст. 333 ГК РФ`, `ст. 54.1 НК РФ`, `п. 2 ст. 39 СК РФ`, `ст. 2.9 КоАП РФ`). При столкновении с конструктором `.hart` ядро останавливается и выводит эскалацию человеку (`CERT_HART_ESCALATION`). Конструктивное доказательство невозможности для `п. 2 ст. 39 СК РФ` зафиксировано в [`FamilySec39.lean`](lean_rf/RFLaw/Semantic/FamilySec39.lean).

---

## Проверка и тесты

```powershell
node --check tools_and_data/ui/app.js
python tools_and_data/golden_fns_verify.py
python tools_and_data/benchmark_89_regions.py
python tools_and_data/citizen_shield_app.py --smoke-test
python examples/api_quickstart.py
python tools_and_data/audit_project.py
```

---

## Полная серия исследований и архитектурной документации (`00–16`)

| Документ | Содержание |
| --- | --- |
| [`00_Канон_и_ссылочная_база.md`](00_Канон_и_ссылочная_база.md) | Единый верифицированный реестр констант РФ (`2025→2026`), 5 темпоральных режимов, методология `[ПФ]/[НП]/[МК]/[ЭК]` |
| [`01_Аудит_трех_работ_по_первоисточникам.md`](01_Аудит_трех_работ_по_первоисточникам.md) | Ревизия зарубежных проектов по Lean 4 в праве (`Kavanagh`, `Lexifina`, `LegalLean`) |
| [`02_Смена_парадигмы_CommonLaw_vs_Право_РФ.md`](02_Смена_парадигмы_CommonLaw_vs_Право_РФ.md) | Романо-германская специфика РФ: иерархия НПА (`13-П`), отсутствие *stare decisis*, источники данных |
| [`03_Экстраполяция_Lexifina_История_линтеры_и_налоги_РФ.md`](03_Экстраполяция_Lexifina_История_линтеры_и_налоги_РФ.md) | Темпоральные режимы РФ, омнибусы, детектор бланкетов, переход НК РФ `176-ФЗ → 425-ФЗ` |
| [`04_Экстраполяция_LegalLean_IR_и_Открытая_текстура_РФ.md`](04_Экстраполяция_LegalLean_IR_и_Открытая_текстура_РФ.md) | Барьер Харта (`FormalisationBoundary`), 8-факторный IR, антикоррупционная связка с `ПП № 96` |
| [`05_Уроки_Kavanagh_и_Дорожная_карта_для_РФ.md`](05_Уроки_Kavanagh_и_Дорожная_карта_для_РФ.md) | Ошибки наивной автоформализации LLM и поэтапная дорожная карта |
| [`06_Эталонная_архитектура_и_прототипы_Lean4_для_РФ.md`](06_Эталонная_архитектура_и_прототипы_Lean4_для_РФ.md) | Чертёж 4-слойного стека Lean 4 |
| [`07_Эксперимент_1_Темпоральность_и_бланкеты_РФ.md`](07_Эксперимент_1_Темпоральность_и_бланкеты_РФ.md) | **Эксперимент 1:** 5 темпоральных шлюзов, `ПКС № 13-П`, алгебра омнибусов, AST-аудит `940` статей |
| [`08_Эксперимент_2_НК_РФ_Обрывы_и_ДиффОракул.md`](08_Эксперимент_2_НК_РФ_Обрывы_и_ДиффОракул.md) | **Эксперимент 2:** Налоговое ядро НК РФ, обрывы `ст. 218`, `145`, `346.13`, `427`, `52 000` дифф-проверок |
| [`09_Эксперимент_3_ЛГРЮЯ_IR_и_Антикоррупция_ПП96.md`](09_Эксперимент_3_ЛГРЮЯ_IR_и_Антикоррупция_ПП96.md) | **Эксперимент 3:** Обратимый ЛГРЮЯ, идемпотентный IR `N1–N4`, детектор `ПП РФ № 96`, `110` кейсов |
| [`10_Теория_возможности_и_пределов_верификации_права_РФ.md`](10_Теория_возможности_и_пределов_верификации_права_РФ.md) | Спектр верифицируемости `V0–V5` и доказательство невозможности для `п. 2 ст. 39 СК РФ` |
| [`11_Архитектура_и_верификация_RFLaw_v2.md`](11_Архитектура_и_верификация_RFLaw_v2.md) | **RFLaw v2:** `ValidDate`, 3-значная логика Клини, DSL `.rflaw`, `54` теоремы, `10/10` мутаций |
| [`12_Доказательное_нормотворчество_RFLaw_v3.md`](12_Доказательное_нормотворчество_RFLaw_v3.md) | **RFLaw v3:** `CompleteProver`, битемпоральность, авторемонт `BillRepair`, `72` теоремы, `13/13` мутаций |
| [`13_Манифест_и_теория_доказательного_права_RFLaw_v4.md`](13_Манифест_и_теория_доказательного_права_RFLaw_v4.md) | **RFLaw v4:** трилемма налогового механизма, бесшовный НДС, сертификаты Карри–Ховарда, `85` теорем |
| [`14_Правовой_Щит_Гражданина_MVP_и_Экосистема_RFLaw_v5.md`](14_Правовой_Щит_Гражданина_MVP_и_Экосистема_RFLaw_v5.md) | **RFLaw v5:** «Правовой Щит Гражданина» MVP, ловушка бедности `ПП № 2330`, `91` теорема, `17/17` мутаций |
| [`15_Журнал_эволюции_решений_и_handoff_RFLaw_v5.md`](15_Журнал_эволюции_решений_и_handoff_RFLaw_v5.md) | Журнал эволюции, честный разбор ошибок (`UX` + код), инварианты и план развития |
| [`16_Прорыв_RFLaw_v1_0_Композиционная_Теория_и_Семантический_Дифф.md`](16_Прорыв_RFLaw_v1_0_Композиционная_Теория_и_Семантический_Дифф.md) | **RFLaw v1.0.0:** композиционная стабильность (`JointTaxBenefit`), полный семантический дифф (`AmendmentImpact`), **89 субъектов РФ**, **`105` теорем**, **`21/21` мутаций** |
