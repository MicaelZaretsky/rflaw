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
    corpus_bomb = CORPORA_DIR / "nkrf_timebomb_2027.rflaw"
    sample_bill = ROOT_DIR / "examples" / "custom_bill_sample.rflaw"

    commands = [
        # 1. Единое пособие (ПП № 2330): 2 взр + 2 дет, доход 75 756 ₽ vs 75 856 ₽
        "SOCIAL_CHECK\t2\t2\t7575600\t0\t1893900\t1837100\t2709300\t8\t0\t5000",
        "SOCIAL_CHECK\t2\t2\t7585600\t0\t1893900\t1837100\t2709300\t8\t0\t5000",
        # 2. Тройной композиционный эффект (НДФЛ 13% + ПП 2330 + ПП 761 ЖКХ) и точная квадратичная ПП 761 (K=Y/ПМ)
        "JOINT_CHECK\t2\t2\t7575600\t0\t1893900\t1837100\t2709300\t8\t0\t950000\t2200",
        "HOUSING761_EXACT\t950000\t2200\t7575600\t7000000\t0",
        # 3. Сравнение 425-ФЗ vs бесшовный НДС при выручке 20 000 001 ₽
        "SEAMLESS_VS_CLIFF\t2000000100",
        # 4. Проверка собственного черновика законопроекта (.rflaw) ядром CompleteProver + граф бланкетов
        f"PROVE_CONSISTENT\t{sample_bill}\t2026-04-01",
        f"PROVE_CONSISTENT\t{corpus_draft}\t2026-02-15",
        "CHECK_CROSS_GRAPH\tФЗ44-ст14|ПП-1875|ПП-1875|ФЗ|0;НК284|ПП-972|ПП-972|ФЗ|0",
        # 5. Одномоментный дифф vs вечный битемпоральный дифф (∀ d ≥ d₀): ловля «бомбы 2027» уже в 2026-02-15
        f"SEMANTIC_DIFF\t{corpus_base}\t{corpus_bomb}\t2026-02-15",
        f"TEMPORAL_SEMANTIC_DIFF\t{corpus_base}\t{corpus_bomb}\t2026-02-15",
        f"TEMPORAL_SEMANTIC_DIFF\t{corpus_base}\t{corpus_hike}\t2026-02-15",
    ]

    results = run_rf_cli(commands)
    assert len(results) == len(commands), f"Unexpected CLI output lines: {results}"

    print("=== RFLaw v2.0 Quickstart (Direct Native Lean CLI) ===")
    for label, raw in zip(
        [
            "Social @ 75756 RUB",
            "Social @ 75856 RUB (+100 trap)",
            "Joint Triple (NDFL+2330+761) @ 75756",
            "Exact PP 761 K=Y/PM @ 70000 RUB",
            "VAT @ 20M+1 RUB (cliff vs seamless)",
            "Custom bill ORV check",
            "NKRF draft ORV check",
            "Cross-branch blanket cascade",
            "Point-in-time diff (2026-02-15: blind to 2027 bomb)",
            "Forever diff ∀d≥2026-02-15 (catches 2027-01-01 bomb)",
            "Forever diff (base vs 15M hike -> WORSENING_AT)",
        ],
        results,
    ):
        print(f"  [{label}] -> {raw}")


if __name__ == "__main__":
    main()
