"""Minimal stdlib-only quickstart for reusing RFLaw Lean 4 kernel in external apps."""

import pathlib
import sys

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = ROOT_DIR / "tools_and_data"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from consistency_solver import CORPORA_DIR, run_rf_cli


def main() -> None:
    corpus_draft = CORPORA_DIR / "nkrf_usn_nds_draft.rflaw"
    corpus_base = CORPORA_DIR / "nkrf_base_2026.rflaw"
    corpus_hike = CORPORA_DIR / "nkrf_hike_draft_2026.rflaw"
    sample_bill = ROOT_DIR / "examples" / "custom_bill_sample.rflaw"

    commands = [
        # 1. Единое пособие (ПП № 2330): 2 взр + 2 дет, доход 75 756 ₽ vs 75 856 ₽
        "SOCIAL_CHECK\t2\t2\t7575600\t0\t1893900\t1837100\t2709300\t8\t0\t5000",
        "SOCIAL_CHECK\t2\t2\t7585600\t0\t1893900\t1837100\t2709300\t8\t0\t5000",
        # 2. Тройной композиционный эффект (НДФЛ 13% + ПП 2330 + ПП 761 ЖКХ) у границы 75 756 ₽
        "JOINT_CHECK\t2\t2\t7575600\t0\t1893900\t1837100\t2709300\t8\t0\t950000\t2200",
        # 3. Сравнение 425-ФЗ vs бесшовный НДС при выручке 20 000 001 ₽
        "SEAMLESS_VS_CLIFF\t2000000100",
        # 4. Проверка собственного черновика законопроекта (.rflaw) ядром CompleteProver
        f"PROVE_CONSISTENT\t{sample_bill}\t2026-04-01",
        f"PROVE_CONSISTENT\t{corpus_draft}\t2026-02-15",
        # 5. Полный семантический дифф редакций (ст. 5 НК / ст. 55 Конституции): рефакторинг vs ухудшение
        f"SEMANTIC_DIFF\t{corpus_base}\t{corpus_base}\t2026-02-15",
        f"SEMANTIC_DIFF\t{corpus_base}\t{corpus_hike}\t2026-02-15",
    ]

    results = run_rf_cli(commands)
    assert len(results) == len(commands), f"Unexpected CLI output lines: {results}"

    print("=== RFLaw v1.0 Quickstart (Direct Native Lean CLI) ===")
    for label, raw in zip(
        [
            "Social @ 75756 RUB",
            "Social @ 75856 RUB (+100 trap)",
            "Joint Triple (NDFL+2330+761) @ 75756",
            "VAT @ 20M+1 RUB (cliff vs seamless)",
            "Custom bill ORV check",
            "NKRF draft ORV check",
            "Semantic diff (base vs base -> EQUIV)",
            "Semantic diff (base vs 15M hike -> WORSENING)",
        ],
        results,
    ):
        print(f"  [{label}] -> {raw}")


if __name__ == "__main__":
    main()
