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

    cmds_stress = []
    cmds_raw = []
    keys = list(subjects.keys())
    for k in keys:
        reg = subjects[k]
        pm_fam_kop = 4 * int(reg["pm_per_capita"]) * 100
        mdd_bps = int(reg["mdd_pct"]) * 100
        jku_raw_kop = int(reg["housing_norm_4"]) * 100
        # Stress test keeps subsidy active near PM (max of recorded norm and m*PM + 2500 RUB)
        jku_eff_kop = max(jku_raw_kop, (pm_fam_kop * mdd_bps) // 10000 + 250_000)
        inc_half_pm_kop = pm_fam_kop // 2
        cmds_stress.append(f"HOUSING761_EXACT\t{jku_eff_kop}\t{mdd_bps}\t{pm_fam_kop}\t{inc_half_pm_kop}\t0")
        cmds_raw.append(f"HOUSING761_EXACT\t{jku_raw_kop}\t{mdd_bps}\t{pm_fam_kop}\t{inc_half_pm_kop}\t0")

    outs = run_rf_cli(cmds_stress + cmds_raw)
    assert len(outs) == 2 * len(keys)
    outs_stress = outs[: len(keys)]
    outs_raw = outs[len(keys) :]

    rows = []
    naive50_broken_count = 0
    raw_json_broken_count = 0
    sharp_monotone_count = 0
    for i, k in enumerate(keys):
        reg = subjects[k]
        c = outs_stress[i].split("\t")
        cr = outs_raw[i].split("\t")
        assert c[0] == "HOUSING761_EXACT" and cr[0] == "HOUSING761_EXACT", f"Bad output for {k}: {outs_stress[i]}"
        h_exact = round(int(c[1]) / 100.0, 2)
        h_linear = round(int(c[2]) / 100.0, 2)
        marg_drop_1k = round(int(c[3]) / 100.0, 2)
        safe_taper_bps = int(c[4])
        drops50 = int(c[5]) == 1
        drops50_raw = int(cr[5]) == 1
        ok_safe = int(c[6]) == 1
        if drops50:
            naive50_broken_count += 1
        if drops50_raw:
            raw_json_broken_count += 1
        if ok_safe:
            sharp_monotone_count += 1
        rows.append({
            "key": k,
            "name": reg["name"],
            "fo": reg["fo"],
            "mdd_pct": reg["mdd_pct"],
            "pm_family_rub": 4 * int(reg["pm_per_capita"]),
            "raw_housing_norm_4_rub": int(reg["housing_norm_4"]),
            "stress_housing_norm_rub": round(max(int(reg["housing_norm_4"]) * 100, (4 * int(reg["pm_per_capita"]) * 100 * int(reg["mdd_pct"]) * 100) // 10000 + 250_000) / 100.0, 2),
            "exact_subsidy_at_half_pm_rub": h_exact,
            "linear_subsidy_at_half_pm_rub": h_linear,
            "quadratic_bonus_at_half_pm_rub": round(h_exact - h_linear, 2),
            "marginal_drop_1k_near_pm_rub": marg_drop_1k,
            "effective_marginal_pct_near_pm": round(marg_drop_1k / 10.0, 1),
            "raw_json_naive_50_breaks": drops50_raw,
            "naive_50_reform_breaks": drops50,
            "sharp_max_taper_pct": round(safe_taper_bps / 100.0, 1),
            "sharp_reform_monotone": ok_safe,
        })

    assert sharp_monotone_count == 89, f"Expected 89/89 sharp monotone, got {sharp_monotone_count}"
    summary = {
        "regions_count": len(rows),
        "raw_json_naive_50_broken_regions": raw_json_broken_count,
        "naive_50_reform_broken_regions": naive50_broken_count,
        "stress_test_note": "raw_json uses recorded housing_norm_4 without uplift; naive_50_reform_broken_regions tests active subsidy near PM (jku = max(housing_norm_4, mdd*PM + 2500 RUB)). Not a household prevalence survey.",
        "sharp_bound_monotone_regions": sharp_monotone_count,
        "max_marginal_pct_near_pm": max(r["effective_marginal_pct_near_pm"] for r in rows),
        "min_marginal_pct_near_pm": min(r["effective_marginal_pct_near_pm"] for r in rows),
        "max_quadratic_bonus_rub": max(r["quadratic_bonus_at_half_pm_rub"] for r in rows),
        "regions": rows,
    }
    OUT_FILE.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(
        f"EXACT PP761 89-REGION OK: count={len(rows)}/89, "
        f"raw_broken={raw_json_broken_count}/89, stress_naive50_broken={naive50_broken_count}/89, "
        f"sharp_monotone={sharp_monotone_count}/89, "
        f"emtr_near_pm=[{summary['min_marginal_pct_near_pm']}% .. {summary['max_marginal_pct_near_pm']}%]"
    )


if __name__ == "__main__":
    main()
