"""Benchmark 16 cross-branch SOZD/statutory corpora and CrossGraph dependencies via rf_cli."""

import json
import pathlib
import sys
import time

BASE_DIR = pathlib.Path(__file__).resolve().parent
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

from consistency_solver import RES_DIR, run_rf_cli

SOZD_DIR = BASE_DIR / "corpora_sozd"
OUT_FILE = RES_DIR / "v12_sozd_benchmark.json"


def main() -> None:
    files = sorted(SOZD_DIR.glob("*.rflaw"))
    assert len(files) == 16, f"Expected 16 SOZD corpora, found {len(files)}"

    check_date = "2026-02-15"
    results = []
    for fp in files:
        t0 = time.perf_counter()
        tmp_rep = RES_DIR / f"_sozd_rep_{fp.stem}.rflaw"
        try:
            outs = run_rf_cli([
                f"CHECK_BLANKETS\t{fp}\t{check_date}",
                f"PROVE_DEAD\t{fp}\t{check_date}",
                f"PROVE_CONSISTENT\t{fp}\t{check_date}",
                f"SYNTH_REPAIR\tSPEC\t{fp}\t{check_date}\t{tmp_rep}",
            ])
        finally:
            if tmp_rep.exists():
                tmp_rep.unlink()

        dt_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        b_cols = outs[0].split("\t")
        d_cols = outs[1].split("\t")
        c_cols = outs[2].split("\t")
        r_cols = outs[3].split("\t")
        assert b_cols[0] == "CORPUS_AUDIT", f"{fp.name}: {outs[0]}"
        assert d_cols[0] == "DEAD_NORMS", f"{fp.name}: {outs[1]}"

        norms_cnt = int(b_cols[1])
        broken_cnt = int(b_cols[2])
        dead_cnt = int(d_cols[1])
        consistent = c_cols[0] == "KERNEL_CONSISTENT"
        repair_steps = int(r_cols[1]) if r_cols[0] == "REPAIR_OK" else -1
        results.append({
            "file": fp.name,
            "norms_count": norms_cnt,
            "broken_blankets_count": broken_cnt,
            "dead_norms_count": dead_cnt,
            "consistent": consistent,
            "conflict_pair": None if consistent else c_cols[1],
            "repair_steps": repair_steps,
            "elapsed_ms": dt_ms,
        })

    # Run inter-corpus CrossGraph contagion & cycle check across SOZD dependencies
    cross_edges = ";".join([
        "НК284-ИТ-Льгота|ПП-972-РеестрИТ|ПП-972|НК_РФ|1",
        "ПП-972-РеестрИТ|Приказ-711-Минцифры|Приказ-711|ФОИВ|0",
        "ФЗ44-ст14-Нацрежим|ПП-1875-Перечень|ПП-1875|ФЗ|1",
        "ПП-1875-Перечень|Приказ-Минпромторг-Бланкет|Приказ-МПТ|ФОИВ|0",
        "ЖК159-Субсидия|ПП-761-Правила|ПП-761|ФЗ|1",
        "ПП-761-Правила|Приказ-РегМДД|Приказ-Рег|ФОИВ|1",
        "Омнибус-Общепит0|Отмененный-Классификатор-ОКВЭД|ОКВЭД-2025|НК_РФ|0",
        "Петля-А|Петля-Б|Омнибус-А|КоАП_РФ|1",
        "Петля-Б|Петля-А|Омнибус-Б|КоАП_РФ|1",
    ])
    cg_line = run_rf_cli([f"CHECK_CROSS_GRAPH\t{cross_edges}"])[0]
    cg_cols = cg_line.split("\t")
    assert cg_cols[0] == "CROSS_GRAPH", f"Bad CROSS_GRAPH output: {cg_line}"

    summary = {
        "corpora_count": len(results),
        "total_norms": sum(r["norms_count"] for r in results),
        "clean_corpora_count": sum(1 for r in results if r["consistent"] and r["broken_blankets_count"] == 0 and r["dead_norms_count"] == 0),
        "conflicts_detected_count": sum(1 for r in results if not r["consistent"]),
        "broken_blankets_total": sum(r["broken_blankets_count"] for r in results),
        "dead_norms_total": sum(r["dead_norms_count"] for r in results),
        "cross_graph": {
            "edges_count": int(cg_cols[1]),
            "has_cycle": int(cg_cols[2]) == 1,
            "dangling_count": int(cg_cols[3]),
            "cascade_affected_count": int(cg_cols[4]),
            "dangling_nodes": cg_cols[5].split(",") if cg_cols[5] != "NONE" else [],
            "cascade_nodes": cg_cols[6].split(",") if cg_cols[6] != "NONE" else [],
        },
        "corpora": results,
    }
    OUT_FILE.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(
        f"SOZD-16 BENCHMARK OK: corpora={summary['corpora_count']}/16, "
        f"norms={summary['total_norms']}, clean={summary['clean_corpora_count']}, "
        f"conflicts={summary['conflicts_detected_count']}, "
        f"cross_graph=(edges={summary['cross_graph']['edges_count']}, "
        f"cycle={summary['cross_graph']['has_cycle']}, "
        f"dangling={summary['cross_graph']['dangling_count']} -> cascade={summary['cross_graph']['cascade_affected_count']})"
    )


if __name__ == "__main__":
    main()
