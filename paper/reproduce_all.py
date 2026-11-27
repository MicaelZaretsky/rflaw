"""Full reproducibility driver and arXiv paper verification for RFLaw v2.0."""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPER_DIR = os.path.dirname(os.path.abspath(__file__))
RESULTS_DIR = os.path.join(ROOT, "tools_and_data", "results")
BIN_EXE = os.path.join(ROOT, "lean_rf", ".lake", "build", "bin", "rf_cli.exe")
os.makedirs(RESULTS_DIR, exist_ok=True)


def check_latex_and_bib() -> dict:
    tex_path = os.path.join(PAPER_DIR, "rflaw_v2_arxiv.tex")
    bib_path = os.path.join(PAPER_DIR, "references.bib")
    tex = open(tex_path, "r", encoding="utf-8").read()
    bib = open(bib_path, "r", encoding="utf-8").read()

    # Check balanced begin/end environments
    begins = re.findall(r"\\begin\{([A-Za-z0-9_*]+)\}", tex)
    ends = re.findall(r"\\end\{([A-Za-z0-9_*]+)\}", tex)
    if begins.count("document") != 1 or ends.count("document") != 1:
        raise AssertionError("document environment mismatch in tex")
    for env in set(begins) | set(ends):
        if begins.count(env) != ends.count(env):
            raise AssertionError(f"Unbalanced LaTeX environment: {env}")

    # Check every \cite{...} key exists in references.bib
    bib_keys = set(re.findall(r"@\w+\{([^,\s]+),", bib))
    cites: set[str] = set()
    for grp in re.findall(r"\\cite\{([^}]+)\}", tex):
        for k in grp.split(","):
            cites.add(k.strip())
    missing = sorted(cites - bib_keys)
    if missing:
        raise AssertionError(f"Missing BibTeX keys: {missing}")

    # Zero local user path leaks
    if "C:/Users/" in tex or "C:\\Users\\" in tex:
        raise AssertionError("Personal path leak in TeX")

    return {
        "tex_bytes": len(tex.encode("utf-8")),
        "bib_entries": len(bib_keys),
        "cited_keys": sorted(cites),
        "environments_balanced": True,
    }


def check_axioms_and_mutations() -> tuple[dict, dict]:
    ax_path = os.path.join(RESULTS_DIR, "axioms_v20_audit.log")
    if not os.path.exists(ax_path):
        raise FileNotFoundError(ax_path)
    ax_txt = open(ax_path, "r", encoding="utf-8").read()
    thms = [
        ln for ln in ax_txt.splitlines()
        if "depends on axioms:" in ln or "does not depend on any axioms" in ln
    ]
    sorry_cnt = sum(1 for ln in thms if "sorryAx" in ln)
    rb_cnt = sum(1 for ln in thms if "Lean.ofReduceBool" in ln)
    if len(thms) != 132 or sorry_cnt != 0 or rb_cnt != 0:
        raise AssertionError(f"Unexpected axiom audit: thms={len(thms)}, sorry={sorry_cnt}, rb={rb_cnt}")

    mut_path = os.path.join(RESULTS_DIR, "v20_mutation_report.json")
    if not os.path.exists(mut_path):
        raise FileNotFoundError(mut_path)
    mut = json.load(open(mut_path, "r", encoding="utf-8"))
    if (
        mut.get("killed_count") != 27
        or mut.get("total_mutations") != 27
        or mut.get("mutation_score_pct") != 100.0
        or mut.get("all_source_hashes_restored") is not True
    ):
        raise AssertionError(
            f"Mutation failure: {mut.get('killed_count')}/{mut.get('total_mutations')} "
            f"({mut.get('mutation_score_pct')}%)"
        )

    return (
        {"theorems": len(thms), "sorryAx": sorry_cnt, "ofReduceBool": rb_cnt},
        {
            "killed": mut["killed_count"],
            "total": mut["total_mutations"],
            "kill_rate_pct": mut["mutation_score_pct"],
        },
    )


def check_benchmarks_and_cli() -> dict:
    pp761 = json.load(open(os.path.join(RESULTS_DIR, "v11_pp761_89_report.json"), "r", encoding="utf-8"))
    sozd = json.load(open(os.path.join(RESULTS_DIR, "v12_sozd_benchmark.json"), "r", encoding="utf-8"))

    assert pp761["regions_count"] == 89, pp761["regions_count"]
    assert pp761["raw_json_naive_50_broken_regions"] == 0, pp761["raw_json_naive_50_broken_regions"]
    assert pp761["naive_50_reform_broken_regions"] == 84, pp761["naive_50_reform_broken_regions"]
    assert pp761["sharp_bound_monotone_regions"] == 89, pp761["sharp_bound_monotone_regions"]

    exp2 = json.load(open(os.path.join(RESULTS_DIR, "exp2_diff_results.json"), "r", encoding="utf-8"))
    assert exp2["total_profiles"] == 52000, exp2["total_profiles"]
    assert exp2["unknown_cmd_count"] == 0, exp2["unknown_cmd_count"]
    assert exp2["mismatch_count"] == 0, exp2["mismatch_count"]

    assert sozd["corpora_count"] == 16, sozd["corpora_count"]
    assert sozd["total_norms"] == 40, sozd["total_norms"]

    by_district: dict[str, dict[str, int]] = {}
    for reg in pp761["regions"]:
        d_name = reg.get("district", reg.get("fo", "OTHER"))
        slot = by_district.setdefault(d_name, {"regions": 0, "broken": 0, "sharp": 0})
        slot["regions"] += 1
        if reg.get("naive_50_broken"):
            slot["broken"] += 1
        if reg.get("sharp_monotone"):
            slot["sharp"] += 1

    base = os.path.join(ROOT, "tools_and_data", "corpora", "nkrf_base_2026.rflaw")
    bomb = os.path.join(ROOT, "tools_and_data", "corpora", "nkrf_timebomb_2027.rflaw")
    cli_in = "\n".join([
        f"SEMANTIC_DIFF\t{base}\t{bomb}\t2026-02-15",
        f"TEMPORAL_SEMANTIC_DIFF\t{base}\t{bomb}\t2026-02-15",
        f"TEMPORAL_SEMANTIC_DIFF\t{base}\t{base}\t2026-02-15",
        "",
    ])
    p = subprocess.run([BIN_EXE, "batch"], input=cli_in, capture_output=True, text=True, encoding="utf-8")
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    lines = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()]
    assert lines[0].startswith("SEMANTIC_DIFF\tNON_WORSENING\t"), lines[0]
    assert lines[1].startswith("TEMPORAL_SEMANTIC_DIFF\tWORSENING_AT\t2027-01-01\t"), lines[1]
    assert lines[2].startswith("TEMPORAL_SEMANTIC_DIFF\tNON_WORSENING_FOREVER\t"), lines[2]

    return {
        "pp761_89": {
            "total": pp761["regions_count"],
            "raw_baseline_broken": pp761["raw_json_naive_50_broken_regions"],
            "naive50_broken": pp761["naive_50_reform_broken_regions"],
            "sharp_monotone": pp761["sharp_bound_monotone_regions"],
            "emtr_min_pct": pp761["min_marginal_pct_near_pm"],
            "emtr_max_pct": pp761["max_marginal_pct_near_pm"],
            "max_quadratic_bonus_rub": pp761["max_quadratic_bonus_rub"],
            "by_district": by_district,
        },
        "exp2_oracle": {
            "total_profiles": exp2["total_profiles"],
            "unknown_cmd_count": exp2["unknown_cmd_count"],
            "mismatch_count": exp2["mismatch_count"],
            "ndfl_zero_month_carry_cases": exp2.get("ndfl_zero_month_carry_cases", 0),
        },
        "sozd_16": {
            "corpora": sozd["corpora_count"],
            "norms": sozd["total_norms"],
            "clean": sozd["clean_corpora_count"],
            "conflicts": sozd["conflicts_detected_count"],
            "cross_graph": sozd["cross_graph"],
        },
        "timebomb_cli": {
            "point_in_time_2026_02_15": lines[0],
            "forever_from_2026_02_15": lines[1],
            "self_forever": lines[2],
        },
    }


def main() -> int:
    tex_info = check_latex_and_bib()
    ax_info, mut_info = check_axioms_and_mutations()
    bench_info = check_benchmarks_and_cli()
    out = {
        "version": "2.0.1",
        "latex": tex_info,
        "axioms": ax_info,
        "mutations": mut_info,
        **bench_info,
    }
    out_path = os.path.join(RESULTS_DIR, "v20_paper_tables.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=2)
    print(
        f"REPRODUCE_ALL OK: thms={ax_info['theorems']}, mut={mut_info['killed']}/{mut_info['total']}, "
        f"pp761={bench_info['pp761_89']['naive50_broken']}/{bench_info['pp761_89']['total']} broken, "
        f"sozd={bench_info['sozd_16']['corpora']}/{bench_info['sozd_16']['norms']} norms, "
        f"tex_cites={len(tex_info['cited_keys'])} -> {os.path.relpath(out_path, ROOT)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
