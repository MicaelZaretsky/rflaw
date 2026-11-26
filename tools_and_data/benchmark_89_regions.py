"""Benchmark all 89 Russian federal subjects through the native Lean 4 rf_cli engine."""

import json
import pathlib
import sys

BASE_DIR = pathlib.Path(__file__).resolve().parent
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

from consistency_solver import RES_DIR, run_rf_cli

REGIONS_FILE = BASE_DIR / "data" / "regions_ru_2026.json"
OUT_FILE = RES_DIR / "v10_89_regions_report.json"


def main() -> None:
    all_entries = json.loads(REGIONS_FILE.read_text(encoding="utf-8"))
    subjects = {k: v for k, v in all_entries.items() if k != "rf_avg"}
    assert len(subjects) == 89, f"Expected 89 subjects, found {len(subjects)}"

    cmds = []
    keys = list(subjects.keys())
    for k in keys:
        reg = subjects[k]
        pm = int(reg["pm_per_capita"])
        pmc = int(reg["pm_child"])
        mrot = int(reg["mrot"])
        jku = int(reg["housing_norm_4"])
        mdd_bps = int(reg["mdd_pct"]) * 100
        pm_fam_kop = 4 * pm * 100
        # 1. Exactly at 1 PM threshold, 2. +100 RUB over 1 PM, 3. Joint triple check at 1 PM
        cmds.append(f"SOCIAL_CHECK\t2\t2\t{pm_fam_kop}\t0\t{pm*100}\t{pmc*100}\t{mrot*100}\t8\t0\t5000")
        cmds.append(f"SOCIAL_CHECK\t2\t2\t{pm_fam_kop + 10000}\t0\t{pm*100}\t{pmc*100}\t{mrot*100}\t8\t0\t5000")
        cmds.append(f"JOINT_CHECK\t2\t2\t{pm_fam_kop}\t0\t{pm*100}\t{pmc*100}\t{mrot*100}\t8\t0\t{jku*100}\t{mdd_bps}")

    outs = run_rf_cli(cmds)
    assert len(outs) == 3 * len(keys)

    rows = []
    trap_losses = []
    for i, k in enumerate(keys):
        reg = subjects[k]
        s_at = outs[3 * i].split("\t")
        s_over = outs[3 * i + 1].split("\t")
        j_at = outs[3 * i + 2].split("\t")
        assert s_at[0] == "SOCIAL_CHECK" and s_over[0] == "SOCIAL_CHECK" and j_at[0] == "JOINT_CHECK"

        tot_at_rub = round(int(s_at[7]) / 100.0, 2)
        tot_over_rub = round(int(s_over[7]) / 100.0, 2)
        trap_annual_drop_rub = round((tot_at_rub - tot_over_rub) * 12, 2)
        joint_cur_delta = round((int(j_at[5]) - int(j_at[4])) / 100.0, 2)
        joint_seam_delta = round((int(j_at[7]) - int(j_at[6])) / 100.0, 2)
        guarantee_bps = int(j_at[10])

        assert trap_annual_drop_rub > 150_000, f"Trap missing for {k}: {trap_annual_drop_rub}"
        assert joint_cur_delta < 0, f"Joint triple trap missing for {k}: {joint_cur_delta}"
        assert joint_seam_delta > 0, f"Seamless joint reform failed monotonicity for {k}: {joint_seam_delta}"

        trap_losses.append((trap_annual_drop_rub, reg["name"]))
        rows.append({
            "key": k,
            "name": reg["name"],
            "fo": reg["fo"],
            "pm_per_capita": reg["pm_per_capita"],
            "pm_child": reg["pm_child"],
            "mdd_pct": reg["mdd_pct"],
            "housing_norm_4": reg["housing_norm_4"],
            "pm_family_rub": 4 * int(reg["pm_per_capita"]),
            "poverty_trap_annual_loss_rub": trap_annual_drop_rub,
            "joint_plus1k_current_delta_rub": joint_cur_delta,
            "joint_plus1k_seamless_delta_rub": joint_seam_delta,
            "guaranteed_incentive_pct": round(guarantee_bps / 100.0, 1),
        })

    trap_losses.sort()
    summary = {
        "regions_count": len(rows),
        "all_have_poverty_trap": True,
        "all_joint_reform_monotone": True,
        "min_annual_trap_loss_rub": trap_losses[0][0],
        "min_trap_region": trap_losses[0][1],
        "max_annual_trap_loss_rub": trap_losses[-1][0],
        "max_trap_region": trap_losses[-1][1],
        "regions": rows,
    }
    OUT_FILE.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(
        f"89 REGIONS BENCHMARK OK: count={len(rows)}/89, "
        f"trap_range=[{trap_losses[0][0]:,.0f} .. {trap_losses[-1][0]:,.0f}] RUB/yr, "
        f"all_monotone=True"
    )


if __name__ == "__main__":
    main()
