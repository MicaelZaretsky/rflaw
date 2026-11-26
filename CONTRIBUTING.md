# Руководство контрибьютора RFLaw (`v0.9.0`)

Спасибо за интерес к развитию доказательного права на Lean 4!

## Инварианты репозитория (обязательно для всех PR)

1. **Ноль дыр и подмен в доказательствах:** запрещены `sorry`, `axiom`, `native_decide` в коде `lean_rf/RFLaw/`. Каждая универсальная теорема должна быть зарегистрирована в [`lean_rf/RFLaw/Audit.lean`](lean_rf/RFLaw/Audit.lean) и проходить `#print axioms` без `sorryAx` и `Lean.ofReduceBool`.
2. **Честная граница Харта:** оценочные категории (ст. 333 ГК РФ, ст. 54.1 НК РФ, ст. 39 СК РФ) должны моделироваться через конструктор `.hart` и останавливать автоматическое решение с передачей человеку/суду.
3. **Zero-CDN в UI и отчётах:** HTML/CSS/JS в `tools_and_data/ui/` и генерируемые отчёты не должны содержать внешних ссылок (`http://` или `https://`).
4. **Портативность ссылок:** в `*.md` документах используйте только относительные пути внутри репозитория (никаких `C:/Users/...`).
5. **Кроссплатформенность:** код Python (`tools_and_data/`, `examples/`) должен работать на Linux, macOS и Windows без обязательных сторонних библиотек для ядра MVP (`rf_cli` + HTTP API).

## Как добавить новую норму, теорему или корпус

1. **Новый расчёт / теорема в Lean 4:**
   - Добавьте модуль или расширьте существующий в `lean_rf/RFLaw/`.
   - Докажите универсальное свойство (`theorem ...`) и при необходимости добавьте команду в `lean_rf/RFLaw/Main.lean`.
   - Зарегистрируйте `#print axioms ...` в [`lean_rf/RFLaw/Audit.lean`](lean_rf/RFLaw/Audit.lean).
   - Добавьте минимум 1 целевой тест в `tools_and_data/mutation_test.py`, проверяющий, что поломка логики немедленно ловится компилятором Lean или оракулом.
2. **Новый законопроект на русском DSL (`.rflaw`):**
   - Возьмите за основу шаблон [`examples/custom_bill_sample.rflaw`](examples/custom_bill_sample.rflaw) или корпуса из `tools_and_data/corpora/`.
   - Проверьте его через `rf_cli batch` (`PROVE_CONSISTENT`, `CHECK_BLANKETS`, `PROVE_DEAD`, `SYNTH_REPAIR`).

## Локальная проверка перед коммитом

```bash
cd lean_rf && lake build && cd ..
node --check tools_and_data/ui/app.js
python tools_and_data/golden_fns_verify.py
python tools_and_data/citizen_shield_app.py --smoke-test
python examples/api_quickstart.py
python tools_and_data/audit_project.py
```
