"""Benchmark exact PP RF No. 761 (quadratic K = Y / PM) across all 89 Russian federal subjects."""

import json
import pathlib
import sys

BASE_DIR = pathlib.Path(__file__).resolve().parent
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

from consistency_solver import RES_DIR, run_rf_cli

REGIONS_FILE = BASE_DIR / "data" / "regions_ru_2026.json"
OUT_FILE = RES_DIR / "v11_pp761_89_report.json"


def main() -> None:
    all_entries = json.loads(REGIONS_FILE.read_text(encoding="utf-8"))
    subjects = {k: v for k, v in all_entries.items() if k != "rf_avg"}
    assert len(subjects) == 89, f"Expected 89 subjects, found {len(subjects)}"

    cmds = []
    keys = list(subjects.keys())
    for k in keys:
        reg = subjects[k]
        pm_fam_kop = 4 * int(reg["pm_per_capita"]) * 100
        # Ensure high enough housing norm (max of regional norm and 28% PM_fam) so exact quadratic K=Y/PM is active near PM
        mdd_bps = int(reg["mdd_pct"]) * 100
        jku_eff_kop = max(int(reg["housing_norm_4"]) * 100, (pm_fam_kop * mdd_bps) // 10000 + 250_000)
        inc_half_pm_kop = pm_fam_kop // 2
        cmds.append(f"HOUSING761_EXACT\t{jku_eff_kop}\t{mdd_bps}\t{pm_fam_kop}\t{inc_half_pm_kop}\t0")

    outs = run_rf_cli(cmds)
    assert len(outs) == len(keys)

    rows = []
    naive50_broken_count = 0
    sharp_monotone_count = 0
    for i, k in enumerate(keys):
        reg = subjects[k]
        c = outs[i].split("\t")
        assert c[0] == "HOUSING761_EXACT", f"Bad output for {k}: {outs[i]}"
        h_exact = round(int(c[1]) / 100.0, 2)
        h_linear = round(int(c[2]) / 100.0, 2)
        marg_drop_1k = round(int(c[3]) / 100.0, 2)
        safe_taper_bps = int(c[4])
        drops50 = int(c[5]) == 1
        ok_safe = int(c[6]) == 1
        if drops50:
            naive50_broken_count += 1
        if ok_safe:
            sharp_monotone_count += 1
        rows.append({
            "key": k,
            "name": reg["name"],
            "fo": reg["fo"],
            "mdd_pct": reg["mdd_pct"],
            "pm_family_rub": 4 * int(reg["pm_per_capita"]),
            "exact_subsidy_at_half_pm_rub": h_exact,
            "linear_subsidy_at_half_pm_rub": h_linear,
            "quadratic_bonus_at_half_pm_rub": round(h_exact - h_linear, 2),
            "marginal_drop_1k_near_pm_rub": marg_drop_1k,
            "effective_marginal_pct_near_pm": round(marg_drop_1k / 10.0, 1),
            "naive_50_reform_breaks": drops50,
            "sharp_max_taper_pct": round(safe_taper_bps / 100.0, 1),
            "sharp_reform_monotone": ok_safe,
        })

    assert sharp_monotone_count == 89, f"Expected 89/89 sharp monotone, got {sharp_monotone_count}"
    summary = {
        "regions_count": len(rows),
        "naive_50_reform_broken_regions": naive50_broken_count,
        "sharp_bound_monotone_regions": sharp_monotone_count,
        "max_marginal_pct_near_pm": max(r["effective_marginal_pct_near_pm"] for r in rows),
        "min_marginal_pct_near_pm": min(r["effective_marginal_pct_near_pm"] for r in rows),
        "max_quadratic_bonus_rub": max(r["quadratic_bonus_at_half_pm_rub"] for r in rows),
        "regions": rows,
    }
    OUT_FILE.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(
        f"EXACT PP761 89-REGION OK: count={len(rows)}/89, "
        f"naive50_broken={naive50_broken_count}/89, "
        f"sharp_monotone={sharp_monotone_count}/89, "
        f"emtr_near_pm=[{summary['min_marginal_pct_near_pm']}% .. {summary['max_marginal_pct_near_pm']}%]"
    )


if __name__ == "__main__":
    main()
