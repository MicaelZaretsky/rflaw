# Changelog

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
