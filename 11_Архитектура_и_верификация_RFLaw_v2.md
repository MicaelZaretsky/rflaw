# 11. Архитектура и верификация `RFLaw v2`: аудит дефектов v1, сильная трёхзначная логика норм, решатель Z3 и независимая проверка на кейсах ФНС

> **Статус модуля:** Итоговый архитектурный и верификационный отчёт версии **v2** (построенной поверх критического аудита прототипа v1 из глав `00–10`). Опирается на канонические положения [00_Канон_и_ссылочная_база.md](00_Канон_и_ссылочная_база.md) (`[ПФ]`, `[НП]`, `[МК]`, `[ЭК]`).
> **Верифицированное ядро и инструменты `RFLaw v2` (`Lean 4.24.0`, `stdlib-only`, без `Mathlib`):**
> - Корень библиотеки: [RFLaw.lean](lean_rf/RFLaw.lean) (`14` активных библиотечных модулей + исполняемый CLI [Main.lean](lean_rf/RFLaw/Main.lean) + [Audit.lean](lean_rf/RFLaw/Audit.lean) + [Tests.lean](lean_rf/RFLaw/Tests.lean))
> - Ядро темпоральности и иерархии: [Date.lean](lean_rf/RFLaw/Core/Date.lean), [Temporal.lean](lean_rf/RFLaw/Core/Temporal.lean), [Hierarchy.lean](lean_rf/RFLaw/Core/Hierarchy.lean)
> - Бланкеты и омнибусы: [Amendments.lean](lean_rf/RFLaw/Blanket/Amendments.lean), [CorpusFindings.lean](lean_rf/RFLaw/Blanket/CorpusFindings.lean)
> - Логика норм, З-значный вывод, непротиворечивость и русский DSL `.rflaw`: [Syntax.lean](lean_rf/RFLaw/NormLogic/Syntax.lean), [Semantics.lean](lean_rf/RFLaw/NormLogic/Semantics.lean), [Consistency.lean](lean_rf/RFLaw/NormLogic/Consistency.lean), [DSL.lean](lean_rf/RFLaw/NormLogic/DSL.lean)
> - Семейное право (теорема предела): [FamilySec39.lean](lean_rf/RFLaw/Semantic/FamilySec39.lean)
> - Налоговое ядро НК РФ v2: [Types.lean](lean_rf/RFLaw/NKRF/Types.lean), [NDFL.lean](lean_rf/RFLaw/NKRF/NDFL.lean), [USN_NDS.lean](lean_rf/RFLaw/NKRF/USN_NDS.lean), [Theorems.lean](lean_rf/RFLaw/NKRF/Theorems.lean)
> - Корпусы `.rflaw`, оракулы и стенды v2: [nkrf_usn_nds_draft.rflaw](tools_and_data/corpora/nkrf_usn_nds_draft.rflaw), [gk_sk_koap_mixed.rflaw](tools_and_data/corpora/gk_sk_koap_mixed.rflaw), [consistency_solver.py](tools_and_data/consistency_solver.py), [golden_fns_verify.py](tools_and_data/golden_fns_verify.py), [mutation_test.py](tools_and_data/mutation_test.py)
> - Логи и JSON-результаты: [lake_v2_build.log](tools_and_data/results/lake_v2_build.log), [axioms_v2_audit.log](tools_and_data/results/axioms_v2_audit.log), [v2_consistency_report.json](tools_and_data/results/v2_consistency_report.json), [v2_golden_fns.json](tools_and_data/results/v2_golden_fns.json), [v2_mutation_report.json](tools_and_data/results/v2_mutation_report.json).

---

## 11.1. Критический аудит `RFLaw v1` и реестр исправленных дефектов

Инженерная ревизия прототипа `v1` (описанного в главах `07–10`) показала, что при формально зелёной сборке `0 sorry` система содержала серию серьёзных юридических и верификационных изъянов. Архитектура **`RFLaw v2`** полностью перепроектирована с нуля вокруг честных квантифицированных теорем, зависимого календарного типа, SMT-поиска противоречий и независимых от кода эталонов.

| № | Дефект в прототипе `v1` | Правовая / инженерная суть ошибки | Решение в `RFLaw v2` | Чем защищено от регрессии |
| :-: | --- | --- | --- | --- |
| **1** | **Ошибка п. 1 ст. 5 НК РФ в `Temporal.lean`** | `max(pub + 1 мес., следПериод(pub))`: закон с годовым периодом, опубликованный `05.12.2025`, в `v1` ошибочно получал минимум `05.01.2026`. По п. 1 ст. 5 НК РФ и позициям КС РФ (`159-О`, `17-П`) нужен 1-й день очередного периода **после** истечения 1 месяца — т.е. `01.01.2027` | Зависимый календарный тип [`ValidDate`](lean_rf/RFLaw/Core/Date.lean#L27-L34) и формула `periodStartOnOrAfter p (nextDay (addOneMonth pub))` в [`minLegalEntry`](lean_rf/RFLaw/Core/Temporal.lean#L79-L84) | Теорема `taxWorsening_entryIsPeriodBoundary`, `#guard` в [`Tests.lean`](lean_rf/RFLaw/Tests.lean#L19-L22), кейс `FNS_02`, мутация `M01` |
| **2** | **Неконституционный ранг `subjectLaw` и несимметричный `lex specialis`** | Закон субъекта вне ст. 73 стоял выше Указа Президента РФ и ПП РФ (нарушение ч. 5 ст. 76, ст. 90, ст. 115 Конституции РФ); взаимный цикл `specialOverIds` зависел от порядка аргументов | Полная решётка [`effectiveRank`](lean_rf/RFLaw/Core/Hierarchy.lean#L56-L67): `100 > 95 > 80 > 70/0 > 65 (ст. 73) > 60 (ФЗ/Кодекс) > 50 (Указ) > 40 (ПП) > 35 (субъект вне ст. 73) > 30 (ФОИВ) > 10`; цикл `lex specialis → .unresolved` и ключ `(effectiveFrom?, adoptedDate, eoOrder)` | Теоремы `resolveConflict_antisymm`, `resolveConflictOnDate_antisymm`, `presDecreeBeatsSubjectOutsideArt73`, `subjectArt73BeatsFz`, мутации `M03` и `M04` |
| **3** | **6 ошибок расчёта НК РФ + двойной вычет НДС в `netProfitKop`** | Годовой расчёт УСН вместо помесячного, взносы МСП в целых рублях без учёта ЕПВБ, отсутствие вычета взносов на УСН-6 (ст. 346.21), неверный НДС для цены «с НДС» (5/105–22/122), пропорциональный НПД вместо хронологии 422-ФЗ, потеря переноса детского вычета НДФЛ; при аудите `v2` дополнительно выявлен двойной вычет НДС в `netProfitKop` для `.vatIncluded` | Помесячный движок [`calcBusinessMonthly`](lean_rf/RFLaw/NKRF/USN_NDS.lean#L193-L301), взносы в копейках с ЕПВБ (`roundBpsToKop`, ст. 431(5)), слёт с УСН с 1-го числа месяца `m` (ст. 346.13(4)), НДС с `m+1` (ст. 145(5)), выделение НДС по СД-4-3/11836@, вычет взносов 50%/100%, учёт `totalGrossKop` в `netProfitKop`, [`calcNpdChrono`](lean_rf/RFLaw/NKRF/USN_NDS.lean#L329-L349) и [`annualChildDedByMonths`](lean_rf/RFLaw/NKRF/NDFL.lean#L41-L50) | Теоремы [`NKRF/Theorems.lean`](lean_rf/RFLaw/NKRF/Theorems.lean), `11/11` кейсов ФНС (`FNS_01–FNS_10`), мутации `M05–M08` |
| **4** | **Тавтология в `FamilySec39.lean` и игнорирование `hasPrenup`** | Теорема невозможности `v1` сводилась к `∃ x y, x ≠ y` из-за искусственного экзистенциального квантора; ветка `hasPrenup` не использовала условия брачного договора | Аксиоматическая несовместимость [`art39p2_axioms_inconsistent`](lean_rf/RFLaw/Semantic/FamilySec39.lean#L45-L56): не существует никакой функции `f : MarriageCase → ShareSplit`, одновременно выполняющей `SumToTotal`, `ChildHousingFloor` и `ContributionFloor`; плюс `splitWithPrenup_honorsContract` | Аксиоматический аудит в `Audit.lean` (`[propext, Quot.sound]`, `0 sorry`) |
| **5** | **Pipe-CSV вместо читаемого DSL и ложные тревоги `PP96_NO_TERM`** | Формат через `\|` и `~` нечитаем для юриста; в расчётных материальных нормах («ставка НДС 5%», нет срока действия) срабатывал ложный флаг широты дискреции `PP96_NO_TERM` | Тотальный русский парсер карточек `.rflaw` ([`DSL.lean`](lean_rf/RFLaw/NormLogic/DSL.lean)) с кириллическими идентификаторами + классификатор [`NormClass`](lean_rf/RFLaw/NormLogic/Syntax.lean#L74-L78) (`ПРОЦЕДУРНАЯ` vs `РАСЧЕТНАЯ`) в [`auditPP96v2`](lean_rf/RFLaw/NormLogic/Consistency.lean#L258-L276) | Теорема `substantiveCalc_noTermFalsePositive`, `#guard` round-trip в `Tests.lean`, мутация `M09` |
| **6** | **«Театр доказательств» и самокопирующий оракул (`nkrf_oracle.py`)** | Единичные проверки через `decide` маскировались под `theorem`; Python-оракул дублировал те же упрощения и ошибки, что и Lean-код `v1`; мутационный тест только менял числа в JSON, а не исходники `.lean` | Жёсткое разделение: `54` универсальные (`∀`) теоремы в [`Audit.lean`](lean_rf/RFLaw/Audit.lean), регрессионные `#guard` — в [`Tests.lean`](lean_rf/RFLaw/Tests.lean); независимый оракул [`golden_fns_cases.json`](tools_and_data/data/golden_fns_cases.json) и реальные правки `.lean` в [`mutation_test.py`](tools_and_data/mutation_test.py) | `10/10` убитых мутаций исходников с контролем SHA-256 восстановления файлов |
| **7** | **Зависимость от внешнего пути `SCRATCH_RF`** | Скрипты `fetch_pravo_corpus.py` и `parse_ru_ast.py` падали на путях внешней временной сессии; в отчёте оставалась внешняя ссылка за пределы проекта | Полный перенос данных в локальный каталог [`tools_and_data/data/`](tools_and_data/data/key_acts_metadata.json) и запрет внешних ссылок в [`audit_project.py`](tools_and_data/audit_project.py) | `broken_links = 0`, `external_links = 0` в `audit_project.py` |
| **8** | **Баг подавления неконфликтующей нормой (найден Z3 при разработке v2)** | Первая версия `isDefeatedBy` проверяла лишь приоритет акта `other` над `n`, не проверяя, конфликтуют ли их последствия. В результате статья НК о ставке НДС «побеждала» регламент ФОИВ о приёме декларации, скрывая `DEONTIC_DEADLOCK` внутри ФОИВ | В [`isDefeatedBy`](lean_rf/RFLaw/NormLogic/Consistency.lean#L86-L88) добавлена обязательная проверка `(effectsConflict n.effect other.effect).isSome && ...` | Мутация `M10_Consistency_unrelated_defeater_bug` (убивается именно контуром Z3 + Lean) |

---

## 11.2. Четырёхслойная архитектура `RFLaw v2` и разделение доверенного ядра (TCB)

В отличие от `v1`, в **`RFLaw v2`** граница доверия проходит строго между **недоверенным поисковым решателем (`Z3`)** и **доверенным детерминированным ядром (`Lean 4.24.0` + `rf_cli.exe`)**:
- **`Z3 5.4.1.0`** переводит логические формулы карточек `.rflaw` в пары булевых предикатов сильной трёхзначной логики Клини `(is_true, is_false)` (где оценочное понятие `ХАРТ(...)` отображается в `(False, False)`), ищет контрпримеры (совместно выполнимые пары противоречивых норм, мёртвые нормы `UNSAT`, пробелы покрытия шкалы), но **его ответ не считается доказательством сам по себе**;
- найденный `Z3` вектор фактов (`witness_bools`, `witness_ints`) передаётся на вход нативного бинарника [`rf_cli.exe`](lean_rf/RFLaw/Main.lean) (`VERIFY_CONFLICT`), который прогоняет **реальный скомпилированный Lean-алгоритм** `findConflictsAt`, защищённый доказанными в ядре теоремами `conflictWitness_refutes_consistency` и `conflictWitness_has_active_pair`.

```mermaid
flowchart TD
    DSL["Корпусы карточек .rflaw (nkrf_usn_nds_draft, gk_sk_koap_mixed)"] --> Parser["Слой 2: NormLogic.DSL (тотальный русский парсер)"]
    Z3["Недоверенный решатель Z3 (сильная 3-значная логика Клини, UNSAT / SAT свидетели)"] -->|"Кандидаты фактов (bools, ints)"| CLI["Доверенное ядро: rf_cli.exe (Lean 4.24.0, stdlib-only)"]
    Parser --> Semantics["Слой 2: NormLogic.Semantics и Consistency (NNF, оценка норм, конфликты, ПП 96 v2)"]
    Core["Слой 1: Core.Date (ValidDate), Core.Temporal (5 шлюзов, ст. 5 НК), Core.Hierarchy (ПКС 13-П, ст. 73)"] --> Semantics
    Blanket["Слой 1b: Blanket.Amendments и CorpusFindings (омнибусы, бланкеты)"] --> Semantics
    NKRF["Слой 3: NKRF v2 (Types, NDFL, USN_NDS, Theorems)"] --> CLI
    Semantics --> CLI
    CLI -->|"LEAN_CERTIFIED / BROKEN_BLANKET / BIZ_V2"| Reports["Артефакты v2_consistency_report.json и v2_golden_fns.json"]
    Golden["Независимые эталоны ФНС (golden_fns_cases.json, 11 кейсов)"] --> CLI
    Mut["Слой 4: Мутационный стенд (mutation_test.py, 10 мутаций .lean)"] --> CLI
```

---

## 11.3. Реестр `54` универсальных теорем (`RFLaw/Audit.lean`) и регрессионный слой (`RFLaw/Tests.lean`)

Чистый прогон [`lake clean && lake build`](tools_and_data/results/lake_v2_build.log) собирает `35` целей без единого предупреждения и ошибки. Пакетная проверка аксиом [`Audit.lean`](lean_rf/RFLaw/Audit.lean) (лог [`axioms_v2_audit.log`](tools_and_data/results/axioms_v2_audit.log)) фиксирует ровно **`54` квантифицированные теоремы** (`0 sorryAx`, `0 Lean.ofReduceBool`, допустимы лишь стандартные аксиомы ядра `[propext, Classical.choice, Quot.sound]`), а все точечные регрессионные `#guard`-проверки вынесены в [`Tests.lean`](lean_rf/RFLaw/Tests.lean).

| Группа модулей | Кол-во теорем | Ключевые верифицированные свойства `[МК]` | Аксиомы в `axioms_v2_audit.log` |
| --- | :-: | --- | --- |
| `RFLaw.Core.Date` | **7** | `ValidDate.toYMD_injective`, `toYMD_lt_nextDay`, `toYMD_le_addDays`, `toYMD_lt_addOneMonth`, `le_periodStartOnOrAfter`, `isPeriodStart_periodStartOnOrAfter`, `toYMD_le_shiftToNextWorkingDay` | `[propext, Quot.sound]` (и `Classical.choice` для границ периода) |
| `RFLaw.Core.Temporal` | **7** | `taxWorsening_entryIsPeriodBoundary`, `notEffectiveBeforePublication`, `foivWithoutMinyustVoid`, `notEffectiveOnOrAfterRepeal`, `taxNotEffectiveBeforeArt5Floor`, `mandatory247OnlyAfterWindow`, `selectArt10Sanction_neverWorsens` | `[propext, Quot.sound]` (`[propext]` у ст. 10 УК; `Classical.choice` у границы периода ст. 5) |
| `RFLaw.Core.Hierarchy` | **7** | `resolveConflict_antisymm`, `resolveConflict_self_unresolved`, `resolveConflictOnDate_antisymm`, `ks13P_specialFzBeatsCode`, `subjectArt73BeatsFz`, `presDecreeBeatsSubjectOutsideArt73`, `sameDayResolvedByEoOrder` | `[propext, Quot.sound]` |
| `RFLaw.Blanket.Amendments` | **6** | `disjointTargetPatchesCommute`, `nonCommutativeSameArticle`, `sameDateUnresolvableWithoutEo`, `eoOrderResolvesSameDayConflict`, `deadBlanketNeverValid`, `repealNoteNeverBroken` | `[]` / `[propext]` / `[propext, Quot.sound]` |
| `RFLaw.NormLogic.Semantics` | **8** | `evalCmp_negate`, `toNNF_preserves_truth`, `toNNF_idempotent`, `simplifyFormula_preserves_truth`, `evalNorm_inactive_notEffective`, `evalNorm_hartPremise_blocksAuto`, `evalNorm_falsePremise_notTriggered`, `evalNorm_exceptionBlocks` | `[]` / `[propext]` / `[propext, Quot.sound]` |
| `RFLaw.NormLogic.Consistency` | **6** | `effectsConflict_symm`, `conflictWitness_refutes_consistency`, `conflictWitness_has_active_pair`, `brokenTemporalBlanket_sound`, `substantiveCalc_noTermFalsePositive`, `citizenRight_noDiscretionFlag` | `[propext]` / `[propext, Quot.sound]` |
| `RFLaw.Semantic.FamilySec39` | **2** | `art39p2_axioms_inconsistent`, `art39p1_equalSplit_valid` (плюс дефиниционная `splitWithPrenup_honorsContract`) | `[propext, Quot.sound]` |
| `RFLaw.NKRF.*` | **11** | `roundArt52_49Down`, `roundArt52_50Up`, `calcVatIncludedKop_le_gross`, `steppedTax_zeroOnZero`, `steppedTax_monotone_in_income`, `ndfl_appliedDed_le_salary`, `usn6_employer_deduction_capped_50pct`, `usn6_soleProp_deduction_bounded`, `mspMonthMil_le_generalMonthMil`, `vatIncluded_netBase_le_gross`, `hyst12Q_blocksUntil12AndOpensAfter` | `[]` / `[propext]` / `[propext, Quot.sound]` |
| **Итого в `Audit.lean`** | **54** | Все проверки `Tests.lean` также проходят с кодом `0` | **`0 sorryAx`, `0 Lean.ofReduceBool`** |

---

## 11.4. Формальная проверка непротиворечивости корпусов (`Z3` + сертификация в ядре Lean)

Запуск [`consistency_solver.py`](tools_and_data/consistency_solver.py) анализирует два многонормативных корпуса в формате `.rflaw`, отчитываясь в [`v2_consistency_report.json`](tools_and_data/results/v2_consistency_report.json) `[ЭК]`:

1. **Корпус [`nkrf_usn_nds_draft.rflaw`](tools_and_data/corpora/nkrf_usn_nds_draft.rflaw) (`11` норм, базовая дата `2026-02-15`):**
   - **Сертифицировано `3` неустранённых конфликта (`LEAN_CERTIFIED`):**
     - `НК-164-п8-ставка5-2026` ↔ `Проект-ФЗ-Общепит-НДС0` (`RATE_COLLISION`: ставка `5%` vs `0%`; свидетель Z3 `доходПредГод = 2 340 353 025` коп., `доходТекГод = 2 725 000 000` коп., `отрасльОбщепит = 1`);
     - `НК-164-п8-ставка7-2026` ↔ `Проект-ФЗ-Общепит-НДС0` (`RATE_COLLISION`: ставка `7%` vs `0%`; свидетель Z3 `доходПредГод = 2 000 000 001` коп., `доходТекГод = 2 725 000 001` коп.);
     - `ФОИВ-Регламент-ПриемДекл` ↔ `ФОИВ-Ограничение-ЭЦП` (`DEONTIC_DEADLOCK`: инспекция одновременно обязана в 10 дней принять декларацию и не вправе принимать её при `электроннаяСдача = 1`, `эцпПодтверждена = 0`).
   - **Мёртвая (недостижимая) норма `UNSAT`:** `Проект-Мертвая-Норма` (`доходТекГод > 5000000000 И доходТекГод <= 2000000000`).
   - **Темпоральный разрыв бланкета во времени:** норма `НК-ст427-БланкетОКВЭД` вступила `2026-01-01`, а целевой подзаконный акт `ФОИВ-ПереченьОКВЭД-Задержка` вступает лишь `2026-03-02` → на даты `2026-01-15` и `2026-02-15` ядро Lean фиксирует `1` разорванную ссылку, а на `2026-03-10` разрыв автоматически закрывается (`0`).
   - **Точность антикоррупционного аудита ПП РФ № 96:** `calc_no_term_false_positives = 0` на всех расчётных нормах (`РАСЧЕТНАЯ`), при этом реальный дефектный приказ `ФОИВ-Коррупц-Проверка` (`ПРОЦЕДУРНАЯ`) получил весь корректный набор флагов (`PP96_NO_TERM`, `PP96_VPRAVE`, `PP96_OPEN_FOIV`).
   - **Пробел доменного покрытия (`Z3`):** при выборе пониженных ставок `5%/7%` область `[0 .. 490.5 млн ₽]` покрыта без зазоров (`gap_found: false`), а при выборе общей ветки `22%` без отдельной карточки для ставки 22% `Z3` предъявляет точный свидетель пробела `2 383 059 649` коп. (`23 830 596.49 ₽`).

2. **Корпус [`gk_sk_koap_mixed.rflaw`](tools_and_data/corpora/gk_sk_koap_mixed.rflaw) (`11` норм, дата `2025-06-01`):**
   - **Сертифицирован `1` конфликт (`VALIDITY_COLLISION`):** `ГК-ст168-п1-оспоримость` vs `Проект-Сделка-Конфликт` (крупная сделка с нарушением закона без посягательства на публичный интерес одновременно оспорима и ничтожна).
   - **Коллизия, разрешённая иерархией Конституции РФ (`resolved_conflicts_by_hierarchy = 1`):** потенциальная коллизия `ЗаконСубъекта-ст73` (`ПРАВО`) ↔ `ФЗ-Вторжение-ст73` (`ЗАПРЕЩЕНО`) автоматически снята ядром Lean по ч. 6 ст. 76 / ст. 73 Конституции РФ в пользу закона субъекта РФ.
   - **Изоляция открытой текстуры Харта (`5` норм):** `ГК-ст10-п1`, `ГК-ст333`, `СК-ст39-п2`, `НК-ст54.1`, `КоАП-ст2.9` не допускают ложного автоприговора и выводятся на усмотрение суда/органа.

3. **Четыре верифицированных `1`-рублёвых налоговых «обрыва» в `v2` (`verified_tax_cliffs_v2`):**

| Налоговый обрыв | Порог +1 руб. | Нагрузка / налог до (₽) | После (₽) | Падение чистого дохода (коп.) | Дополнительно |
| --- | --- | -: | -: | -: | --- |
| `NDFL_450k_child_ded` | `450 000 → 450 001` (3 детей) | `109 044` | `110 370` | `-132 500` | Скачок налога `+1 326 ₽` при потере вычета за месяц |
| `USN_VAT_20M_425FZ_2026` | Прошлый год `20 000 000 → 20 000 001` | `1 080 000` | `1 980 000` | `-90 000 000` | Триггер НДС 5% с 1-го мес. (`+900 000 ₽`) |
| `MSP_OKVED_70_2026` | Доля ОКВЭД `70.00% → 69.99%` | `5 363 022` | `7 500 000` | `-213 697 800` | Потеря льготы 15% с 2026 г. (`+2 136 978 ₽`) |
| `USN_CAP_490_5M_2026_DEC_LOSS` | Доход года `490 500 000 → 490 500 001` | `58 042 500` | `65 690 000` | `-764 749 907` | Слёт с УСН в **`12`-м месяце** (`+7 647 500 ₽`) |

---

## 11.5. Независимый оракул ФНС (`11/11`) и мутационное тестирование исходников (`10/10 = 100%`)

### 1. Контрольные кейсы по НК РФ и разъяснениям ФНС ([v2_golden_fns.json](tools_and_data/results/v2_golden_fns.json)) `[ЭК]`
Все **`11/11`** вручную выверенных по первичным нормам и письмам ФНС контрольных сценариев совпали с точностью до копейки/рубля:
- `FNS_01_art5_425fz_nov28` / `FNS_02_art5_dec05_bugfix`: `425-ФЗ` от `28.11.2025` законно вступает `2026-01-01`; аналогичный закон от `05.12.2025` блокируется до **`2027-01-01`** (`violates = 1`).
- `FNS_03_art427_msp_60k_2026` / `FNS_04_art427_msp_cross_epvb_2026`: взносы МСП в 2026 г. при зарплате `60 000 ₽/мес` дают ровно **`18 115 116` коп.** (`181 151 ₽/год`, `15 095.93 ₽/мес`); при `300 000 ₽/мес` и пересечении ЕПВБ `2 979 000 ₽` в 10-м месяце — ровно **`60 104 058` коп.** (`601 041 ₽`).
- `FNS_05_sd4_3_11836_vat_inc_5_105`: выручка с НДС `1 260 000 ₽` (`105 000 ₽/мес`, расчётный НДС `5/105` по Письму ФНС от 30.12.2025 № СД-4-3/11836@) → НДС **`60 000 ₽`**, база УСН **`1 200 000 ₽`**, УСН-6 **`72 000 ₽`**, чистый денежный результат `netProfitKop = 112 800 000` (**`1 128 000 ₽`**, без двойного вычета НДС).
- `FNS_06a_usn6_ip_100pct_deduction` / `FNS_06b_usn6_employer_50pct_cap`: ИП без работников вычитает фиксированные `57 390 ₽` до `2 610 ₽`; работодатель с `60 000 ₽` налога ограничивается ровно 50% (`30 000 ₽`).
- `FNS_07_art145_monthly_vat_start_next_month`: превышение порога `20 млн ₽` в мае включает НДС `5%` ровно с 1 июня (месяцы 6–12 по `1 млн ₽` = `350 000 ₽` НДС).
- `FNS_08_art346_13_monthly_loss_may`: превышение `490.5 млн ₽` в мае теряет УСН именно с **5-го месяца** (`1–4` на УСН `24 млн ₽`, `5–12` на ОСНО — прибыль `100 млн ₽`, НДС `264 млн ₽`).
- `FNS_09_npd_chrono_422fz`: чеки `1.5М (4%) + 0.8М (6%) + 0.2М (>2.4М)` дают строго НПД `108 000 ₽` + НДФЛ `26 000 ₽` = `134 000 ₽`.
- `FNS_10_ndfl_carryover_art218`: нулевой доход за январь–февраль не сжигает детские вычеты; накопление за март–декабрь (50 000 ₽/мес, порог `450 000 ₽` после 9-го рабочего месяца) даёт `11 × 1 400 = 15 400 ₽` вычета и налог `62 998 ₽`.

### 2. Реальное мутационное тестирование исходников Lean ([v2_mutation_report.json](tools_and_data/results/v2_mutation_report.json)) `[ЭК]`
В отличие от синтетических тестов `v1`, скрипт [`mutation_test.py`](tools_and_data/mutation_test.py) последовательно вносит `10` реальных семантических поломок прямо в `.lean`-исходники, проверяя три последовательных барьера защиты, а по завершении гарантирует побайтовое восстановление всех файлов по SHA-256 (`all_source_hashes_restored: true`, общее время `64.93 с`):

| ID мутации | Целевой модуль `.lean` | Внесённый дефект | Чем обезврежена | Время (с) |
| --- | --- | --- | --- | -: |
| `M01_Temporal_st5_bug_reintroduced` | `Core/Temporal.lean` | Возврат бага `v1` в п. 1 ст. 5 НК РФ (`05.12 → 05.01`) | **`LEAN_PROOF_OR_GUARD`** | `2.56` |
| `M02_Temporal_foiv_no_minyust` | `Core/Temporal.lean` | Допуск приказов ФОИВ без регистрации в Минюсте | **`LEAN_PROOF_OR_GUARD`** | `2.23` |
| `M03_Hierarchy_subject_above_president` | `Core/Hierarchy.lean` | Возврат бага `v1`: закон субъекта вне ст. 73 выше Указа | **`LEAN_PROOF_OR_GUARD`** | `2.33` |
| `M04_Hierarchy_lex_specialis_asymm` | `Core/Hierarchy.lean` | Потеря симметрии при цикле `lex specialis` | **`LEAN_PROOF_OR_GUARD`** | `2.34` |
| `M05_USN_disable_usn6_deduction` | `NKRF/USN_NDS.lean` | Отключение вычета взносов в УСН-6 | **`LEAN_PROOF_OR_GUARD`** | `5.82` |
| `M06_USN_vat_included_not_deducted` | `NKRF/USN_NDS.lean` | Неисключение расчётного НДС 5/105 из базы УСН | **`GOLDEN_FNS_ORACLE`** | `8.71` |
| `M07_USN_msp_ignore_epvb_cap` | `NKRF/USN_NDS.lean` | Игнорирование потолка ЕПВБ для тарифа МСП | **`LEAN_PROOF_OR_GUARD`** | `5.71` |
| `M08_USN_no_monthly_vat_next_month` | `NKRF/USN_NDS.lean` | Отключение старта НДС со следующего месяца (ст. 145) | **`GOLDEN_FNS_ORACLE`** | `8.44` |
| `M09_Consistency_calc_no_term_pp96` | `NormLogic/Consistency.lean` | Ложные `PP96_NO_TERM` на расчётных нормах | **`LEAN_PROOF_OR_GUARD`** | `5.88` |
| `M10_Consistency_unrelated_defeater_bug` | `NormLogic/Consistency.lean` | Подавление ФОИВ неконфликтующим ФЗ (`isDefeatedBy`) | **`Z3_CONSISTENCY_SOLVER`** | `11.38` |
| **Итог (`10 / 10 = 100.0%`)** | — | **`7` доказательствами Lean + `2` эталонами ФНС + `1` связкой Z3/Lean** | Ни одна мутация не выжила | **`64.93`** |

Распределение `7 + 2 + 1` наглядно подтверждает главный архитектурный тезис проекта: математические доказательства Lean отлавливают нарушения алгебраических законов и инвариантов, но именно независимые эталоны ФНС (`M06`, `M08`) и связка со внешним SMT-решателем (`M10`) закрывают семантические ошибки предметной области, проходящие компилятор с `0 sorry`.

---

## 11.6. Исторический архив `v1`, пределы применимости и вектор `v3`

- **Статус артефактов `v1`:** Модули `RFLaw/Semantic/{IR,Normalise,LangLib,PP96,BridgeB8}.lean` и скрипты [nkrf_oracle.py](tools_and_data/nkrf_oracle.py), [wind_tunnel_ru.py](tools_and_data/wind_tunnel_ru.py) сознательно исключены из импорта корневого [`RFLaw.lean`](lean_rf/RFLaw.lean) и сохранены как воспроизводимый исторический архив к главам `07–10`. Весь актуальный стек `v2` опирается исключительно на [`RFLaw.lean`](lean_rf/RFLaw.lean), [`Main.lean`](lean_rf/RFLaw/Main.lean), [`Audit.lean`](lean_rf/RFLaw/Audit.lean), [`Tests.lean`](lean_rf/RFLaw/Tests.lean) и тройку верификаторов (`consistency_solver.py`, `golden_fns_verify.py`, `mutation_test.py`).
- **Принципиальные границы `v2`:** остаётся семантический зазор «естественный юридический текст закона → карточка `.rflaw`» (который сужается читаемостью русского DSL и перекрёстной проверкой, но не может быть закрыт одним тайпчекером); не охвачены региональные пониженные ставки УСН по законам субъектов РФ (требуют параметризованных справочников субъектов), а нормы с открытой текстурой Харта (`V1–V2`) принципиально оставлены в зоне судейской/административной оценки.
- **Вектор развития `v3`:** подключение формального извлечения омнибус-диффов с `publication.pravo.gov.ru` прямо в карточки `.rflaw`, формальная теорема эквивалентности перевода `Z3` и `evalFormula` внутри Lean (доказанный компилятор `Formula → SMT-LIB` со снятием ручного дубляжа в Python) и расширение корпуса `golden_fns_cases.json` на региональные режимы и АУСН.
