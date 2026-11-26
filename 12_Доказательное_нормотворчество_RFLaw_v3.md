# 12. Доказательное нормотворчество в `RFLaw v3`: полный ядровый решатель непротиворечивости, битемпоральное право РФ и синтез минимальных поправок

> **Статус модуля:** Архитектурный и научный отчёт **версии `v3`** — оригинальное развитие проекта, снимающее фундаментальное ограничение существующих систем (`Kavanagh`, `Lexifina`, `LegalLean`, `Catala`, `RFLaw v2`). Опирается на канон [00_Канон_и_ссылочная_база.md](00_Канон_и_ссылочная_база.md) и фундамент [главы 11](11_Архитектура_и_верификация_RFLaw_v2.md).
> **Новые верифицированные модули `RFLaw v3` (`Lean 4.24.0`, `stdlib-only`, без `Mathlib`, `0 sorry`, `0 native_decide`):**
> - Двумерное битемпоральное ядро `(tFact, tEval)`: [Bitemporal.lean](lean_rf/RFLaw/Core/Bitemporal.lean) (`6` универсальных теорем)
> - Полный ядровый решатель непротиворечивости `CorpusConsistentOn`: [CompleteProver.lean](lean_rf/RFLaw/NormLogic/CompleteProver.lean) (`5` универсальных метатеорем)
> - Синтезатор минимальных правовых поправок: [BillRepair.lean](lean_rf/RFLaw/NormLogic/BillRepair.lean) (`3` универсальные теоремы)
> - Прямые ядровые доказательства для законопроектов: [VerifiedBills.lean](lean_rf/RFLaw/VerifiedBills.lean) (`4` прямые теоремы, `4.8 с`, `0` доверия `Z3`)
> - Инструменты PR-шлюза и мутаций `v3`: [legislative_pr_gate.py](tools_and_data/legislative_pr_gate.py), [mutation_test.py](tools_and_data/mutation_test.py)
> - Визуальный отчёт, JSON и логи `v3`: [legislative_pr_report.html](tools_and_data/results/legislative_pr_report.html), [v3_legislative_pr_report.json](tools_and_data/results/v3_legislative_pr_report.json), [v3_mutation_report.json](tools_and_data/results/v3_mutation_report.json), [lake_v3_build.log](tools_and_data/results/lake_v3_build.log), [axioms_v3_audit.log](tools_and_data/results/axioms_v3_audit.log).

---

## 12.1. Потолок «односторонней верификации» и почему нужен переход к `RFLaw v3`

Сравнительный анализ систем формального права (`Kavanagh`, `Lexifina`, `LegalLean`, `Catala`, а также наш собственный стек `RFLaw v2`) выявляет три системных потолка, которые ни один из аналогов не преодолел одновременно:

1. **Односторонняя сертификация (`SAT` проверяем в Lean, а `UNSAT` верим `Z3` на слово):**
   В `RFLaw v2` (как и в `LegalLean`) внешний SMT-решатель `Z3` отлично доказывал *наличие* коллизии (`SAT`-свидетель проверялся в `rf_cli.exe`). Но если `Z3` выдавал `UNSAT` («коллизий нет»), единственной гарантией отсутствия ошибок в парсере Python или в переводе формул оставалось **доверие внешнему решателю** — математического доказательства `CorpusConsistentOn` (`∀ env : FactEnv, findConflictsAt corpus d env = []`) для всех бесконечно многих профилей `env : ℤ^m × Bool^k` ядро Lean не получало.
2. **Одномерная темпоральность (`isActEffectiveOn a d`):**
   Классический шлюз с одной датой `d` принципиально не способен различить момент **совершения юридического факта** (`tFact`) и момент **правоприменения / судебного рассмотрения** (`tEval`). Из-за этого выпадает целый пласт российского права: ретроактивность улучшающих налоговых льгот (`п. 3–4 ст. 5 НК РФ`), запрет ретроактивности ухудшающих норм (`ст. 57 Конституции`, `п. 2 ст. 5 НК РФ`), постановления КС РФ *ex tunc* vs *pro futuro* с переходным окном без правового вакуума (`ст. 79 ФКЗ «О КС РФ»`), а также пересмотр дел по ППВС РФ только при наличии прямой оговорки (`п. 5 ч. 3 ст. 311 АПК РФ`, `п. 5 ч. 4 ст. 392 ГПК РФ`).
3. **Пассивные линтеры вместо конструктивного синтеза поправок:**
   Все существующие системы максимум сообщают законодателю «в строке N найдена коллизия», оставляя устранение регрессии, согласование бланкетов и удаление мёртвых норм вручную. При ручной правке автор поправки нередко порождает новые коллизии с соседними кодексами.

**Вклад `RFLaw v3`** впервые объединяет в чистом `Lean 4.24.0` (`stdlib-only`, без `Mathlib` и без `native_decide`): (а) **полный и звучный ядровый решатель `CompleteProver`**, (б) **двумерное битемпоральное ядро `Bitemporal`**, (в) **автоматический синтезатор минимальных правовых поправок `BillRepair`** с машинной гарантией непротиворечивости результата (`synthesizeRepairPlan_sound`) и сквозным **PR-шлюзом законопроектов** [`legislative_pr_gate.py`](tools_and_data/legislative_pr_gate.py).

```mermaid
flowchart TD
    Base["Базовый корпус (.rflaw) + пакет поправок PR (BillOp)"] --> Gate["PR-шлюз законопроектов (legislative_pr_gate.py)"]
    Gate --> CoreBT["Слой 1: Core.Bitemporal (tFact, tEval, ст. 5 НК, КС exTunc/proFuturo, ВС АПК 311)"]
    Gate --> CP["Слой 2a: CompleteProver (клеточное разбиение Z, PartialEnv, 0 доверия Z3)"]
    CP -->|"KERNEL_CONSISTENT / KERNEL_CONFLICT"| Z3["Перекрёстная проверка Z3 (consistency_solver)"]
    CP -->|"Обнаружена коллизия, мёртвая норма или разрыв бланкета"| Synth["Слой 2b: BillRepair (SPEC / CARVEOUT / ALIGN_ENTRY / REMOVE_DEAD)"]
    Synth -->|"Выдача плана поправок + финальная проверка isCleanCorpus"| Recert["Повторная ядровая сертификация в rf_cli.exe + Z3"]
    Recert --> Outputs["Артефакты PR: nkrf_repaired_bill.rflaw, v3_legislative_pr_report.json, legislative_pr_report.html"]
```

---

## 12.2. Теорема о конечном клеточном разбиении порогов (`CompleteProver.lean`)

Ключевая математическая идея модуля [`CompleteProver.lean`](lean_rf/RFLaw/NormLogic/CompleteProver.lean) состоит в следующем: хотя пространство фактических сред `FactEnv` (`String → Bool` и `String → Int`) бесконечно, любая конечная группа норм обращается к числовой переменной `v` лишь через конечный упорядоченный список порогов `ts := normsThresh rel v` (`sortUnique` всех констант `c` из `intCmp v op c`).

1. **Конечное клеточное разбиение числовой оси:**
   Функция [`cellReps`](lean_rf/RFLaw/NormLogic/CompleteProver.lean#L121-L123) разбивает всё множество `ℤ` на конечное число интервалов и граничных точек (`t₁ - 1`, `t₁`, `t₁ + 1`, …, `tₖ`, `tₖ + 1`), а отображение сжатия [`snapInt`](lean_rf/RFLaw/NormLogic/CompleteProver.lean#L130-L135) переводит произвольное число `x : ℤ` в представителя его ячейки (`snapInt_mem_cellReps`). Например, для шкалы УСН НДС `4` порога (`20M`, `27.25M`, `49.05M`, …) порождают не более `2k + 1` точек, полностью исчерпывающих `ℤ`.
2. **Теорема сохранения трёхзначной истинности (`[МК]`):**
   Доказано универсально без `sorry`, что `snapInt_preserves_cmp` сохраняет результат всех 6 операций сравнения `<, ≤, >, ≥, =, ≠`, а теорема `evalNorm_snapEnvFor` доказывает тождество:
   $$\forall \text{env} : \text{FactEnv},\quad \text{evalNorm}(n, d, \text{snapEnvFor}(\text{rel}, \text{env})) = \text{evalNorm}(n, d, \text{env}).$$
3. **Локализация пар и частичное отсечение Клини (`PartialEnv`):**
   Для каждой потенциально конфликтующей пары `(n₁, n₂)` проверяются *только* переменные самой пары и её возможных дефитеров `defeaters`, а частичный интерпретатор [`evalFormulaPartial`](lean_rf/RFLaw/NormLogic/CompleteProver.lean#L510-L530) с коротким замыканием сильной логики Клини отсекает ветви сразу, как только одна норма гарантированно ложна/исключена или сработал более сильный дефитер.
4. **Двусторонний сертификат (`proveCorpusConsistent_sound` и `proveCorpusConsistent_witness_refutes`):**
   - Если решатель вернул `.consistent` (`isCorpusConsistentDec = true`), теорема `proveCorpusConsistent_sound` конструктивно даёт `CorpusConsistentOn corpus d` (`∀ env : FactEnv, findConflictsAt corpus d env = []`);
   - если вернул `.conflict wit c`, теорема `proveCorpusConsistent_witness_refutes` строит опровержение `¬ CorpusConsistentOn corpus d`.
   - Тем же единым механизмом без дублирования кода теорема `isNormDeadDec_sound` доказывает логическую недостижимость мёртвой нормы `∀ env, isTriggered n d env = false`.

В модуле [`VerifiedBills.lean`](lean_rf/RFLaw/VerifiedBills.lean) ядро Lean `4.24.0` напрямую (тактикой `by decide`, **без `native_decide`**, время сборки модуля `4.8 с`) доказывает 4 теоремы для реальных законопроектов НК РФ:
- `nkrfBase2026_kernelConsistent` — действующий блок `425-ФЗ` (`УСН + НДС 2026`) непротиворечив для всех налогоплательщиков;
- `nkrfDraft2026_kernelRefuted` — сырой законопроект конструктивно опровергнут свидетелем ядра;
- `nkrfRepaired2026_kernelConsistent` — исправленный законопроект непротиворечив на `10.03.2026` для всех `env : FactEnv`;
- `deadSubsidyNorm_kernelUnreachable` — недостижимость «мёртвой» нормы о субсидии доказана ядром.

---

## 12.3. Двумерное битемпоральное ядро права РФ (`Bitemporal.lean`)

Модуль [`Bitemporal.lean`](lean_rf/RFLaw/Core/Bitemporal.lean) переходит от одномерной проверки `isActEffectiveOn a d` к двумерному шлюзу `isApplicableAt (ba : BitemporalAct) (tFact tEval : ValidDate) : Bool` с `6` доказанными универсальными теоремами и `7/7` верифицированных сценариев в [`legislative_pr_gate.py`](tools_and_data/legislative_pr_gate.py) (`[МК]`, `[ЭК]`):

| Сценарий в PR-шлюзе (`CHECK_BITEMPORAL`) | Основание РФ `[НП]` | `(tFact, tEval)` | Вердикт Lean | Машинная теорема `[МК]` |
| --- | --- | --- | :-: | --- |
| `BT_01_worsening_no_retro` (ухудшающий налог `05.12.2025`, вступил `01.01.2027`) | ст. 57 Конституции, п. 2 ст. 5 НК РФ | `(2026-06-01, 2027-05-01)` | **`0`** | `worseningTax_neverRetroactive` |
| `BT_02_improving_tax_retro` (улучшающая льгота с `01.01.2025`) | п. 3–4 ст. 5 НК РФ | `(2025-06-01, 2026-02-01)` | **`1`** | ретроактивный шлюз `taxImprovingSince` |
| `BT_03_ks_ex_tunc_blocks` (ПКС РФ от `01.04.2026` без отсрочки) | ч. 3 ст. 79 ФКЗ «О КС РФ» | `(2025-06-01, 2026-05-01)` | **`0`** | `ksExTunc_blocksAfterDecision` |
| `BT_04_ks_pro_futuro_grace_ok` (ПКС РФ от `01.04.2026`, отсрочка до `01.10.2026`) | отсрочка утраты силы ФКЗ «О КС РФ» | `(2026-05-01, 2026-06-01)` | **`1`** | `ksProFuturo_preservesDuringGrace` |
| `BT_05_ks_pro_futuro_expired` (та же норма после истечения окна) | то же | `(2026-05-01, 2026-10-01)` | **`0`** | `ksProFuturo_blocksAfterGrace` |
| `BT_06a_vs_plenum_no_retro` (ППВС РФ от `01.03.2026` без оговорки) | п. 5 ч. 3 ст. 311 АПК, п. 5 ч. 4 ст. 392 ГПК | `(2025-11-01, 2026-04-01)` | **`1`** | `vsPlenum_noRetroWithoutClause` |
| `BT_06b_vs_plenum_with_retro` (ППВС РФ от `01.03.2026` с прямой оговоркой) | то же (прямое указание Пленума) | `(2025-11-01, 2026-04-01)` | **`0`** | блокировка в `isVsBlocked` |

Кроме того, теорема `bitemporal_diagonal_eq_unitemporal` доказывает консервативность расширения: при `tFact = tEval` без ретро- и судебных оговорок новая модель строго эквивалентна одномерной `isActEffectiveOn`.

---

## 12.4. Доказательный PR-шлюз законопроектов и синтезатор минимальных поправок (`BillRepair.lean`)

Модуль [`BillRepair.lean`](lean_rf/RFLaw/NormLogic/BillRepair.lean) автоматизирует полный цикл правовой проверки патчей к законодательству. Его критическое инженерное правило, выявленное при первой отладке на смешанном корпусе ГК/СК/КоАП: фильтр мёртвых норм обязан проверять `!normHasOpenTexture n`, чтобы судебные оценочные нормы Харта (`ГК-ст333`, `СК-ст39-п2`, `НК-ст54.1`, `ГК-ст10-п1`, `КоАП-ст2.9`) **никогда не удалялись** как `UNSAT`-дефекты, а оставались изолированными в контуре судебного усмотрения.

Сквозной прогон [`legislative_pr_gate.py`](tools_and_data/legislative_pr_gate.py) зафиксировал в [`v3_legislative_pr_report.json`](tools_and_data/results/v3_legislative_pr_report.json) и визуальном дашборде [`legislative_pr_report.html`](tools_and_data/results/legislative_pr_report.html) следующие результаты `[ЭК]`:

1. **База [`nkrf_base_2026.rflaw`](tools_and_data/corpora/nkrf_base_2026.rflaw) (`4` нормы):** ядро Lean доказывает `KERNEL_CONSISTENT`, `0` мёртвых норм.
2. **Сырой законопроект [`nkrf_usn_nds_draft.rflaw`](tools_and_data/corpora/nkrf_usn_nds_draft.rflaw) (`11` норм):** отклонён (`REJECTED`) — ядро нашло контрпример коллизии `НК-164-п8-ставка5-2026 ↔ Проект-ФЗ-Общепит-НДС0`, доказало мёртвость `Проект-Мертвая-Норма` и выявило разрыв бланкета `НК-ст427-БланкетОКВЭД -> ФОИВ-ПереченьОКВЭД-Задержка`; `Z3` подтвердил `3` конфликта.
3. **Автосинтез поправок в двух равносильных стратегиях (`5` шагов каждая):**
   - **Стратегия `SPEC` ([`nkrf_repaired_bill.rflaw`](tools_and_data/corpora/nkrf_repaired_bill.rflaw)):**
     `REMOVE_DEAD(Проект-Мертвая-Норма)`, `ALIGN_ENTRY(НК-ст427-БланкетОКВЭД, 2026-03-02)`, `LEX_SPECIALIS(Проект-ФЗ-Общепит-НДС0 > НК-164-п8-ставка5-2026)`, `LEX_SPECIALIS(Проект-ФЗ-Общепит-НДС0 > НК-164-п8-ставка7-2026)`, `LEX_SPECIALIS(ФОИВ-Ограничение-ЭЦП > ФОИВ-Регламент-ПриемДекл)`.
   - **Стратегия `CARVEOUT` ([`nkrf_repaired_carveout.rflaw`](tools_and_data/corpora/nkrf_repaired_carveout.rflaw)):**
     удаляет мёртвую норму, синхронизирует бланкет и встраивает точные исключения `КРОМЕ:` в `НК-164-п8-ставка5-2026`, `НК-164-п8-ставка7-2026` и `ФОИВ-Регламент-ПриемДекл` (при отсутствии ЭЦП).
   - **Двойная перекрёстная сертификация обоих файлов:** на все три даты (`2026-02-15`, `2026-03-02`, `2026-03-10`) получено **`KERNEL_CONSISTENT` в ядре Lean**, `0` мёртвых норм, `0` разорванных бланкетов и **`0` сертифицированных конфликтов в `Z3`**.
4. **Межотраслевой PR-аудит [`gk_sk_koap_mixed.rflaw`](tools_and_data/corpora/gk_sk_koap_mixed.rflaw) → [`gk_repaired_bill.rflaw`](tools_and_data/corpora/gk_repaired_bill.rflaw):**
   - `1` шаг поправки (`LEX_SPECIALIS(Проект-Сделка-Конфликт > ГК-ст168-п1-оспоримость)` в `SPEC`, либо `CARVE_OUT` на `ГК-ст168-п1-оспоримость`) переводит корпус в `KERNEL_CONSISTENT` при сохранении всех **`5` норм открытой текстуры Харта** и приоритета `ЗаконСубъекта-ст73` по ч. 6 ст. 76 Конституции РФ.

---

## 12.5. Итоговая сводка верификации `RFLaw v3`

| Контур проверки | Измеренный результат `[МК]` / `[ЭК]` | Ссылка на артефакт |
| --- | --- | --- |
| Чистая сборка `lake clean && lake build` | `43/43` задач, `exit 0` | [`lake_v3_build.log`](tools_and_data/results/lake_v3_build.log) |
| Полный аудит аксиом `RFLaw/Audit.lean` | **`72` универсальные теоремы**, **`0 sorryAx`**, **`0 Lean.ofReduceBool`** | [`axioms_v3_audit.log`](tools_and_data/results/axioms_v3_audit.log) |
| Регрессионные `#guard`-проверки `Tests.lean` | `exit 0` (включая битемпоральные и клеточные тесты) | [`Tests.lean`](lean_rf/RFLaw/Tests.lean) |
| Независимый оракул ФНС/НК РФ | **`11/11` passed** (с точностью до копейки) | [`v2_golden_fns.json`](tools_and_data/results/v2_golden_fns.json) |
| Доказательный PR-шлюз законопроектов | База + 4 автоисправленных корпуса `KERNEL_CERTIFIED`, Z3 `0`, битемпоральных `7/7` | [`v3_legislative_pr_report.json`](tools_and_data/results/v3_legislative_pr_report.json) и [`legislative_pr_report.html`](tools_and_data/results/legislative_pr_report.html) |
| Расширенное мутационное тестирование исходников | **`13/13` killed (`100.0%`)** за `97.87 с` (`M01–M13`), SHA-256 восстановлены (`true`) | [`v3_mutation_report.json`](tools_and_data/results/v3_mutation_report.json) |

Появление новых мутаций **`M11`** (ухудшающая ретроактивность, `13.83 с`), **`M12`** (пропуск ячейки клеточного разбиения, `4.14 с`) и **`M13`** (снятие гарантии чистоты в синтезаторе, `2.22 с`) — все три остановлены на этапе компиляции самой математикой Lean (`LEAN_PROOF_OR_GUARD`) — подтверждает, что инварианты `RFLaw v3` защищены на уровне ядра типов.
