import hashlib
import html
import json
import pathlib
import sys

BASE_DIR = pathlib.Path(__file__).resolve().parent
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

from consistency_solver import (
    CLI_EXE,
    CORPORA_DIR,
    RES_DIR,
    run_rf_cli,
)

ENTITY_SETUP_COST_RUB = 250_000


def make_months_spec(rev_kop: int) -> str:
    base = rev_kop // 12
    rem = rev_kop - 11 * base
    parts = [f"{base},0,0,0" for _ in range(11)] + [f"{rem},0,0,0"]
    return ";".join(parts)


def make_biz_cmd(rev_kop: int) -> str:
    ms = make_months_spec(rev_kop)
    return f"BIZ_V2\t2026\t6\t5\tEXC\t{rev_kop}\t{ms}\t0\t0\t0\t1\t0\t0"


def run_arbitrage_analysis() -> dict:
    # Revenue grid in RUB covering both 20M and 272.5M cliffs, 490.5M USN ceiling, and +1 RUB jumps
    grid_rub = [
        15_000_000,
        20_000_000,
        20_000_001,
        25_000_000,
        35_000_000,
        40_000_000,
        50_000_000,
        60_000_000,
        80_000_000,
        100_000_000,
        150_000_000,
        200_000_000,
        250_000_000,
        272_500_000,
        272_500_001,
        280_000_000,
        300_000_000,
        350_000_000,
        400_000_000,
        450_000_000,
        490_500_000,
        490_500_001,
        500_000_000,
    ]

    # Collect all distinct revenues needed (1 entity + k=2,3,4 splits)
    all_revs_kop = set()
    for r in grid_rub:
        rk = r * 100
        all_revs_kop.add(rk)
        for k in (2, 3, 4):
            q = rk // k
            rem = rk - q * (k - 1)
            all_revs_kop.add(q)
            all_revs_kop.add(rem)

    sorted_kops = sorted(all_revs_kop)
    cmds = []
    for rk in sorted_kops:
        cmds.append(f"SEAMLESS_VS_CLIFF\t{rk}")
        cmds.append(make_biz_cmd(rk))

    outs = run_rf_cli(cmds)
    assert len(outs) == 2 * len(sorted_kops), f"Expected {2*len(sorted_kops)} outputs, got {len(outs)}"

    svc_map = {}
    biz_map = {}
    for i, rk in enumerate(sorted_kops):
        l_svc = outs[2 * i].split("\t")
        l_biz = outs[2 * i + 1].split("\t")
        assert l_svc[0] == "SEAMLESS_VS_CLIFF", f"Bad SEAMLESS_VS_CLIFF line: {outs[2*i]}"
        assert l_biz[0] == "BIZ_V2", f"Bad BIZ_V2 line: {outs[2*i+1]}"
        svc_map[rk] = {
            "rev_kop": int(l_svc[1]),
            "cliff_vat_kop": int(l_svc[2]),
            "seamless_vat_kop": int(l_svc[3]),
            "cliff_net_after_vat_kop": int(l_svc[4]),
            "seamless_net_after_vat_kop": int(l_svc[5]),
        }
        biz_map[rk] = {
            "kept_usn": int(l_biz[1]),
            "vat_bps": int(l_biz[3]),
            "vat_payable_kop": int(l_biz[9]),
            "total_burden_rub": int(l_biz[13]),
            "net_profit_kop": int(l_biz[14]),
        }

    # Check NetMonotone on ordered grid
    cliff_mono_drops = []
    seamless_mono_drops = []
    for idx in range(len(grid_rub) - 1):
        r1 = grid_rub[idx] * 100
        r2 = grid_rub[idx + 1] * 100
        c1 = svc_map[r1]["cliff_net_after_vat_kop"]
        c2 = svc_map[r2]["cliff_net_after_vat_kop"]
        s1 = svc_map[r1]["seamless_net_after_vat_kop"]
        s2 = svc_map[r2]["seamless_net_after_vat_kop"]
        if c2 < c1:
            cliff_mono_drops.append(
                {
                    "from_rev_rub": grid_rub[idx],
                    "to_rev_rub": grid_rub[idx + 1],
                    "net_drop_rub": round((c1 - c2) / 100.0, 2),
                }
            )
        if s2 < s1:
            seamless_mono_drops.append(
                {
                    "from_rev_rub": grid_rub[idx],
                    "to_rev_rub": grid_rub[idx + 1],
                    "net_drop_rub": round((s1 - s2) / 100.0, 2),
                }
            )

    rows = []
    best_cliff_vat_arb = {"net_gain_rub": -1}
    best_seamless_vat_arb = {"net_gain_rub": -1}
    best_full_biz_arb = {"net_gain_rub": -1}

    for r in grid_rub:
        rk = r * 100
        s1 = svc_map[rk]
        b1 = biz_map[rk]

        splits = {}
        opt_cliff_k, opt_cliff_gain = 1, 0.0
        opt_seam_k, opt_seam_gain = 1, 0.0
        opt_biz_k, opt_biz_gain = 1, 0.0

        for k in (2, 3, 4):
            q = rk // k
            rem = rk - q * (k - 1)
            cost_kop = (k - 1) * ENTITY_SETUP_COST_RUB * 100

            cliff_split_vat = (k - 1) * svc_map[q]["cliff_vat_kop"] + svc_map[rem]["cliff_vat_kop"]
            seam_split_vat = (k - 1) * svc_map[q]["seamless_vat_kop"] + svc_map[rem]["seamless_vat_kop"]
            biz_split_burden_rub = (
                (k - 1) * biz_map[q]["total_burden_rub"]
                + biz_map[rem]["total_burden_rub"]
            )

            cliff_gross_save_rub = round((s1["cliff_vat_kop"] - cliff_split_vat) / 100.0, 2)
            cliff_net_save_rub = round((s1["cliff_vat_kop"] - cliff_split_vat - cost_kop) / 100.0, 2)
            seam_gross_save_rub = round((s1["seamless_vat_kop"] - seam_split_vat) / 100.0, 2)
            seam_net_save_rub = round((s1["seamless_vat_kop"] - seam_split_vat - cost_kop) / 100.0, 2)
            biz_gross_save_rub = float(b1["total_burden_rub"] - biz_split_burden_rub)
            biz_net_save_rub = float(biz_gross_save_rub - (k - 1) * ENTITY_SETUP_COST_RUB)

            splits[str(k)] = {
                "cliff_vat_net_gain_rub": cliff_net_save_rub,
                "cliff_vat_gross_gain_rub": cliff_gross_save_rub,
                "seamless_vat_net_gain_rub": seam_net_save_rub,
                "seamless_vat_gross_gain_rub": seam_gross_save_rub,
                "biz_v2_full_net_gain_rub": biz_net_save_rub,
                "biz_v2_full_gross_gain_rub": biz_gross_save_rub,
            }
            if cliff_net_save_rub > opt_cliff_gain:
                opt_cliff_k, opt_cliff_gain = k, cliff_net_save_rub
            if seam_net_save_rub > opt_seam_gain:
                opt_seam_k, opt_seam_gain = k, seam_net_save_rub
            if biz_net_save_rub > opt_biz_gain:
                opt_biz_k, opt_biz_gain = k, biz_net_save_rub

        if opt_cliff_gain > best_cliff_vat_arb["net_gain_rub"]:
            best_cliff_vat_arb = {
                "rev_rub": r,
                "optimal_k": opt_cliff_k,
                "net_gain_rub": opt_cliff_gain,
            }
        if opt_seam_gain > best_seamless_vat_arb["net_gain_rub"]:
            best_seamless_vat_arb = {
                "rev_rub": r,
                "optimal_k": opt_seam_k,
                "net_gain_rub": opt_seam_gain,
            }
        if opt_biz_gain > best_full_biz_arb["net_gain_rub"]:
            best_full_biz_arb = {
                "rev_rub": r,
                "optimal_k": opt_biz_k,
                "net_gain_rub": opt_biz_gain,
                "kept_usn_single": b1["kept_usn"],
            }

        rows.append(
            {
                "rev_rub": r,
                "cliff_vat_rub": round(s1["cliff_vat_kop"] / 100.0, 2),
                "seamless_vat_rub": round(s1["seamless_vat_kop"] / 100.0, 2),
                "cliff_net_after_vat_rub": round(s1["cliff_net_after_vat_kop"] / 100.0, 2),
                "seamless_net_after_vat_rub": round(s1["seamless_net_after_vat_kop"] / 100.0, 2),
                "biz_v2_kept_usn": b1["kept_usn"],
                "biz_v2_vat_bps": b1["vat_bps"],
                "biz_v2_total_burden_rub": b1["total_burden_rub"],
                "optimal_cliff_k": opt_cliff_k,
                "optimal_cliff_net_gain_rub": opt_cliff_gain,
                "optimal_seamless_k": opt_seam_k,
                "optimal_seamless_net_gain_rub": opt_seam_gain,
                "optimal_biz_v2_k": opt_biz_k,
                "optimal_biz_v2_net_gain_rub": opt_biz_gain,
                "splits": splits,
            }
        )

    assert len(cliff_mono_drops) >= 2, f"Expected >=2 cliff drops, got {cliff_mono_drops}"
    assert len(seamless_mono_drops) == 0, f"Seamless scale violated monotonicity: {seamless_mono_drops}"

    return {
        "entity_setup_cost_rub": ENTITY_SETUP_COST_RUB,
        "theoretical_seamless_pair_cap_rub": 6_450_000.02,
        "grid_count": len(grid_rub),
        "cliff_net_monotone_violations": cliff_mono_drops,
        "seamless_net_monotone_violations": seamless_mono_drops,
        "peak_cliff_vat_arbitrage": best_cliff_vat_arb,
        "peak_seamless_vat_arbitrage": best_seamless_vat_arb,
        "peak_full_biz_v2_arbitrage": best_full_biz_arb,
        "rows": rows,
    }


def run_pcc_suite() -> dict:
    nkrf_rep = str(CORPORA_DIR / "nkrf_repaired_bill.rflaw")
    gk_rep = str(CORPORA_DIR / "gk_repaired_bill.rflaw")

    specs = [
        {
            "id": "PC_01_nkrf_obshchepit",
            "title": "НК РФ: нулевой НДС общепита на УСН (ст. 149 / Поправка 2026 побеждает 5% по lex specialis)",
            "corpus": nkrf_rep,
            "corpus_name": "nkrf_repaired_bill.rflaw",
            "date": "2026-02-15",
            "bools": "режимУСН=1;отрасльОбщепит=1;выбранПонижНДС=1;подакциз=0",
            "ints": "доходПредГод=2500000000;доходТекГод=2500000000",
            "target": "Проект-ФЗ-Общепит-НДС0",
            "expected_status": "CERT_VERIFIED",
            "tampers": [
                {"kind": "BOOL", "tdate": "2026-02-15", "tbools": "режимУСН=1;отрасльОбщепит=0;выбранПонижНДС=1;подакциз=0", "label": "Подмена факта: отрасльОбщепит=0"},
                {"kind": "DATE", "tdate": "2025-12-01", "tbools": "NONE", "label": "Подмена даты на 2025-12-01 (до 2026-01-01)"},
            ],
        },
        {
            "id": "PC_02_foiv_ecp",
            "title": "Административный регламент ФНС: запрет приёма декларации без подтверждённой ЭЦП",
            "corpus": nkrf_rep,
            "corpus_name": "nkrf_repaired_bill.rflaw",
            "date": "2026-02-15",
            "bools": "режимУСН=1;эцпПодтверждена=0;электроннаяСдача=1",
            "ints": "NONE",
            "target": "ФОИВ-Ограничение-ЭЦП",
            "expected_status": "CERT_VERIFIED",
            "tampers": [
                {"kind": "BOOL", "tdate": "2026-02-15", "tbools": "режимУСН=1;эцпПодтверждена=1;электроннаяСдача=1", "label": "Подмена факта: эцпПодтверждена=1"},
                {"kind": "DATE", "tdate": "2026-02-05", "tbools": "NONE", "label": "Подмена даты на 2026-02-05 (до вступления приказа 2026-02-11)"},
            ],
        },
        {
            "id": "PC_03_subject_art73",
            "title": "Конституционная коллизия ст. 73: закон субъекта побеждает вторгающийся ФЗ",
            "corpus": gk_rep,
            "corpus_name": "gk_repaired_bill.rflaw",
            "date": "2025-06-01",
            "bools": "местныйРежим73=1",
            "ints": "NONE",
            "target": "ЗаконСубъекта-ст73",
            "expected_status": "CERT_VERIFIED",
            "tampers": [
                {"kind": "BOOL", "tdate": "2025-06-01", "tbools": "местныйРежим73=0", "label": "Подмена факта: местныйРежим73=0"},
                {"kind": "IDX", "tdate": "2025-06-01", "tbools": "NONE", "label": "Подмена индекса победителя в сертификате"},
            ],
        },
        {
            "id": "PC_04_gk333_hart",
            "title": "Открытая текстура Харта: ст. 333 ГК РФ («явная несоразмерность неустойки»)",
            "corpus": gk_rep,
            "corpus_name": "gk_repaired_bill.rflaw",
            "date": "2025-06-01",
            "bools": "заявлениеДолжника=1",
            "ints": "NONE",
            "target": "ГК-ст333",
            "expected_status": "CERT_HART_ESCALATION",
            "tampers": [],
        },
    ]

    cmds = []
    cmd_meta = []
    for sp in specs:
        cmds.append(f"PRODUCE_CERT\t{sp['corpus']}\t{sp['date']}\t{sp['bools']}\t{sp['ints']}\t{sp['target']}")
        cmd_meta.append((sp["id"], "PRODUCE", None))
        for tp in sp["tampers"]:
            cmds.append(
                f"TAMPER_CERT_TEST\t{sp['corpus']}\t{sp['date']}\t{sp['bools']}\t{sp['ints']}\t{tp['kind']}\t{tp['tdate']}\t{tp['tbools']}\t{sp['target']}"
            )
            cmd_meta.append((sp["id"], "TAMPER", tp))

    outs = run_rf_cli(cmds)
    assert len(outs) == len(cmds)

    by_id = {sp["id"]: dict(sp, tamper_results=[]) for sp in specs}
    total_tampers = 0
    rejected_tampers = 0

    for (sid, kind, tp), line in zip(cmd_meta, outs):
        cols = line.split("\t")
        item = by_id[sid]
        if kind == "PRODUCE":
            assert cols[0] == item["expected_status"], f"{sid}: expected {item['expected_status']}, got {line}"
            if cols[0] == "CERT_VERIFIED":
                sha = hashlib.sha256(line.encode("utf-8")).hexdigest()[:16]
                item.update(
                    {
                        "status": "CERT_VERIFIED",
                        "winner_id": cols[1],
                        "proof_steps": int(cols[2]),
                        "effect": cols[3],
                        "motivation": cols[4],
                        "sha256_short": sha,
                    }
                )
            elif cols[0] == "CERT_HART_ESCALATION":
                sha = hashlib.sha256(line.encode("utf-8")).hexdigest()[:16]
                item.update(
                    {
                        "status": "CERT_HART_ESCALATION",
                        "winner_id": cols[1],
                        "proof_steps": 0,
                        "effect": "ЭСКАЛАЦИЯ СУДУ (Харт)",
                        "motivation": f"Машина доказательно отказалась решать за судью: открытый критерий Харта [{cols[2]}] в норме {cols[1]}.",
                        "hart_criteria": cols[2],
                        "sha256_short": sha,
                    }
                )
        else:
            assert cols[0] == "TAMPER_TEST", f"{sid} tamper unexpected: {line}"
            orig_ok = int(cols[1])
            tam_ok = int(cols[2])
            assert orig_ok == 1 and tam_ok == 0, f"{sid} tamper failed to reject! {line}"
            total_tampers += 1
            rejected_tampers += 1
            item["tamper_results"].append(
                {
                    "kind": tp["kind"],
                    "label": tp["label"],
                    "orig_ok": orig_ok,
                    "tampered_ok": tam_ok,
                    "rejected": True,
                }
            )

    cases_out = [by_id[sp["id"]] for sp in specs]
    for c in cases_out:
        c.pop("corpus", None)
        c.pop("tampers", None)

    return {
        "total_cases": len(cases_out),
        "certified_count": sum(1 for c in cases_out if c["status"] == "CERT_VERIFIED"),
        "hart_escalation_count": sum(1 for c in cases_out if c["status"] == "CERT_HART_ESCALATION"),
        "total_tamper_attacks": total_tampers,
        "rejected_tamper_attacks": rejected_tampers,
        "cases": cases_out,
    }


def render_svg_curve(rows: list[dict]) -> str:
    # Filter clean milestone points (exclude duplicate +1 RUB visual overlap, keep smooth 15M..500M)
    pts = [r for r in rows if r["rev_rub"] % 100 != 1]
    W, H = 640, 270
    pad_l, pad_r, pad_t, pad_b = 64, 20, 22, 38
    pw = W - pad_l - pad_r
    ph = H - pad_t - pad_b
    max_x = 500_000_000.0
    max_y = 36_000_000.0  # Max VAT in RUB (~35M)

    def sx(x: float) -> float:
        return pad_l + (x / max_x) * pw

    def sy(y: float) -> float:
        return pad_t + ph - min(1.0, y / max_y) * ph

    cliff_coords = []
    seam_coords = []
    for r in rows:
        x = sx(r["rev_rub"])
        cliff_coords.append(f"{x:.1f},{sy(r['cliff_vat_rub']):.1f}")
        seam_coords.append(f"{x:.1f},{sy(r['seamless_vat_rub']):.1f}")

    # Axis ticks
    y_ticks = [0, 10_000_000, 20_000_000, 30_000_000]
    x_ticks = [20_000_000, 100_000_000, 272_500_000, 400_000_000, 500_000_000]
    grid_lines = []
    for yt in y_ticks:
        yy = sy(yt)
        grid_lines.append(f'<line x1="{pad_l}" y1="{yy:.1f}" x2="{W-pad_r}" y2="{yy:.1f}" stroke="#273244" stroke-dasharray="3,3"/>')
        grid_lines.append(f'<text x="{pad_l-8}" y="{yy+4:.1f}" text-anchor="end" fill="#94a3b8" font-size="11">{yt//1_000_000}М</text>')
    for xt in x_ticks:
        xx = sx(xt)
        lbl = f"{xt/1_000_000:.1f}М".replace(".0М", "М")
        grid_lines.append(f'<line x1="{xx:.1f}" y1="{pad_t}" x2="{xx:.1f}" y2="{H-pad_b}" stroke="#1e293b"/>')
        grid_lines.append(f'<text x="{xx:.1f}" y="{H-16}" text-anchor="middle" fill="#94a3b8" font-size="11">{lbl}</text>')

    return f'''<svg viewBox="0 0 {W} {H}" width="100%" height="{H}" style="background:#0f172a;border-radius:10px;border:1px solid #1e293b">
  {''.join(grid_lines)}
  <polyline fill="none" stroke="#f43f5e" stroke-width="3" points="{' '.join(cliff_coords)}"/>
  <polyline fill="none" stroke="#22c55e" stroke-width="3" points="{' '.join(seam_coords)}"/>
  <circle cx="{sx(20_000_001):.1f}" cy="{sy(1_000_000):.1f}" r="5" fill="#f43f5e"/>
  <circle cx="{sx(272_500_001):.1f}" cy="{sy(19_075_000):.1f}" r="5" fill="#f43f5e"/>
  <rect x="{W-230}" y="12" width="215" height="48" rx="6" fill="#1e293b" opacity="0.92"/>
  <line x1="{W-218}" y1="28" x2="{W-194}" y2="28" stroke="#f43f5e" stroke-width="3"/>
  <text x="{W-188}" y="32" fill="#f8fafc" font-size="12">425-ФЗ (пороговый «обрыв»)</text>
  <line x1="{W-218}" y1="46" x2="{W-194}" y2="46" stroke="#22c55e" stroke-width="3"/>
  <text x="{W-188}" y="50" fill="#f8fafc" font-size="12">Бесшовный НК РФ (Lean-док.)</text>
</svg>'''


def render_svg_arb(rows: list[dict]) -> str:
    sample = [r for r in rows if r["rev_rub"] in (25_000_000, 40_000_000, 60_000_000, 100_000_000, 200_000_000, 300_000_000, 400_000_000, 500_000_000)]
    W, H = 640, 270
    pad_l, pad_r, pad_t, pad_b = 64, 20, 22, 40
    pw = W - pad_l - pad_r
    ph = H - pad_t - pad_b
    max_gain = max(max(r["optimal_cliff_net_gain_rub"], r["optimal_biz_v2_net_gain_rub"]) for r in sample)
    max_gain = max(max_gain, 1_000_000.0)
    bw = pw / max(len(sample), 1)
    bars = []
    for idx, r in enumerate(sample):
        x0 = pad_l + idx * bw + 8
        w_bar = (bw - 20) / 2.0
        g_c = max(0.0, r["optimal_cliff_net_gain_rub"])
        g_s = max(0.0, r["optimal_seamless_net_gain_rub"])
        hc = (g_c / max_gain) * ph
        hs = (g_s / max_gain) * ph
        yc = pad_t + ph - hc
        ys = pad_t + ph - hs
        bars.append(f'<rect x="{x0:.1f}" y="{yc:.1f}" width="{w_bar:.1f}" height="{hc:.1f}" rx="3" fill="#fb7185"/>')
        bars.append(f'<rect x="{x0 + w_bar + 3:.1f}" y="{ys:.1f}" width="{w_bar:.1f}" height="{hs:.1f}" rx="3" fill="#38bdf8"/>')
        bars.append(f'<text x="{x0 + w_bar:.1f}" y="{H - 16}" text-anchor="middle" fill="#94a3b8" font-size="11">{r["rev_rub"]//1_000_000}М</text>')

    return f'''<svg viewBox="0 0 {W} {H}" width="100%" height="{H}" style="background:#0f172a;border-radius:10px;border:1px solid #1e293b">
  <line x1="{pad_l}" y1="{pad_t+ph}" x2="{W-pad_r}" y2="{pad_t+ph}" stroke="#334155"/>
  {''.join(bars)}
  <text x="{pad_l}" y="16" fill="#94a3b8" font-size="11">Чистая выгода от дробления (k=2..4, минус 250 тыс ₽/фирма), макс={max_gain/1e6:.2f}М ₽</text>
  <rect x="{pad_l+10}" y="26" width="235" height="44" rx="6" fill="#1e293b" opacity="0.92"/>
  <rect x="{pad_l+20}" y="36" width="12" height="10" fill="#fb7185"/>
  <text x="{pad_l+38}" y="45" fill="#f8fafc" font-size="11">425-ФЗ НДС: арбитраж дробления</text>
  <rect x="{pad_l+20}" y="52" width="12" height="10" fill="#38bdf8"/>
  <text x="{pad_l+38}" y="61" fill="#f8fafc" font-size="11">Бесшовная шкала (≤ 6.45М ₽ на сплит k=2)</text>
</svg>'''


def write_observatory_html(report: dict, out_path: pathlib.Path) -> None:
    arb = report["arbitrage"]
    pcc = report["proof_carrying"]

    svg_curve = render_svg_curve(arb["rows"])
    svg_arb = render_svg_arb(arb["rows"])

    table_rows = []
    for r in arb["rows"]:
        tag = ""
        if r["rev_rub"] in (20_000_001, 272_500_001):
            tag = '<span class="pill danger">ОБРЫВ (+1 ₽)</span>'
        elif r["rev_rub"] == 490_500_001:
            tag = '<span class="pill danger">ПОТЕРЯ УСН (+1 ₽)</span>'
        table_rows.append(
            f"<tr>"
            f"<td>{r['rev_rub']:,} ₽ {tag}</td>"
            f"<td>{r['cliff_vat_rub']:,.0f} ₽</td>"
            f"<td>{r['seamless_vat_rub']:,.0f} ₽</td>"
            f"<td>k={r['optimal_cliff_k']} ({r['optimal_cliff_net_gain_rub']:,.0f} ₽)</td>"
            f"<td>k={r['optimal_seamless_k']} ({r['optimal_seamless_net_gain_rub']:,.0f} ₽)</td>"
            f"<td>k={r['optimal_biz_v2_k']} ({r['optimal_biz_v2_net_gain_rub']:,.0f} ₽)</td>"
            f"</tr>"
        )

    pcc_cards = []
    for c in pcc["cases"]:
        cls = "ok" if c["status"] == "CERT_VERIFIED" else "warn"
        tam_html = ""
        if c["tamper_results"]:
            lis = "".join(
                f"<li>✅ <code>{html.escape(t['kind'])}</code> — {html.escape(t['label'])} → "
                f"<b>ОТВЕРГНУТО ЯДРОМ</b> (orig={t['orig_ok']}, tampered={t['tampered_ok']})</li>"
                for t in c["tamper_results"]
            )
            tam_html = f"<ul class='tamper-list'>{lis}</ul>"
        else:
            tam_html = "<p class='muted'>Автоматический сертификат не выдаётся: открытый критерий Харта честно эскалирован человеку (суду).</p>"

        pcc_cards.append(
            f'''<div class="card pcc-{cls}">
  <div class="card-head">
    <span class="pill {cls}">{html.escape(c['status'])}</span>
    <b>{html.escape(c['id'])}</b> · <code>{html.escape(c['corpus_name'])}</code>
    <span class="hash">SHA-256: {html.escape(c['sha256_short'])}</span>
  </div>
  <div class="card-title">{html.escape(c['title'])}</div>
  <div class="meta">Норма-победитель: <code>{html.escape(c['winner_id'])}</code> · Последствие: <code>{html.escape(c['effect'])}</code> · Шагов вывода: <b>{c['proof_steps']}</b></div>
  <div class="motivation">{html.escape(c['motivation'])}</div>
  {tam_html}
</div>'''
        )

    doc = f'''<!DOCTYPE html>
<html lang="ru">
<head>
<meta charset="utf-8"/>
<title>RFLaw v4 — Обсерватория доказательного механизма права</title>
<style>
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; font-family: system-ui, -apple-system, 'Segoe UI', sans-serif; background: #020617; color: #e2e8f0; line-height: 1.5; }}
  .wrap {{ max-width: 1260px; margin: 0 auto; padding: 28px 20px 60px; }}
  h1 {{ margin: 0 0 8px; font-size: 28px; color: #f8fafc; }}
  .sub {{ color: #94a3b8; margin-bottom: 24px; font-size: 15px; }}
  .kpis {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); gap: 14px; margin-bottom: 24px; }}
  .kpi {{ background: #0f172a; border: 1px solid #1e293b; border-radius: 12px; padding: 16px; }}
  .kpi .lbl {{ font-size: 12px; color: #94a3b8; text-transform: uppercase; letter-spacing: .04em; }}
  .kpi .val {{ font-size: 24px; font-weight: 700; color: #38bdf8; margin-top: 4px; }}
  .kpi .note {{ font-size: 12px; color: #cbd5e1; margin-top: 4px; }}
  .grid2 {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(520px, 1fr)); gap: 18px; margin-bottom: 24px; }}
  .panel {{ background: #0f172a; border: 1px solid #1e293b; border-radius: 12px; padding: 18px; margin-bottom: 22px; }}
  h2 {{ margin: 0 0 12px; font-size: 19px; color: #f1f5f9; }}
  .sim-grid {{ display: grid; grid-template-columns: 1fr 1fr; gap: 18px; align-items: center; }}
  .sim-box {{ background: #1e293b; border-radius: 10px; padding: 14px; }}
  label {{ display: block; font-size: 13px; color: #cbd5e1; margin-bottom: 6px; }}
  input[type=range] {{ width: 100%; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 13px; }}
  th, td {{ text-align: left; padding: 8px 10px; border-bottom: 1px solid #1e293b; }}
  th {{ color: #94a3b8; font-weight: 600; background: #0b1220; }}
  code {{ background: #1e293b; padding: 2px 6px; border-radius: 4px; color: #7dd3fc; font-size: 12px; }}
  .pill {{ display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 11px; font-weight: 600; }}
  .pill.ok {{ background: #064e3b; color: #6ee7b7; }}
  .pill.warn {{ background: #78350f; color: #fde68a; }}
  .pill.danger {{ background: #7f1d1d; color: #fecaca; margin-left: 6px; }}
  .card {{ background: #0b1220; border: 1px solid #1e293b; border-radius: 10px; padding: 14px 16px; margin-bottom: 12px; }}
  .card-head {{ display: flex; flex-wrap: wrap; gap: 10px; align-items: center; margin-bottom: 6px; }}
  .hash {{ margin-left: auto; font-family: monospace; font-size: 12px; color: #94a3b8; }}
  .card-title {{ font-weight: 600; color: #f8fafc; margin-bottom: 4px; }}
  .meta {{ font-size: 13px; color: #cbd5e1; margin-bottom: 6px; }}
  .motivation {{ background: #0f172a; border-left: 3px solid #38bdf8; padding: 8px 12px; font-size: 13px; color: #e2e8f0; border-radius: 4px; }}
  .tamper-list {{ margin: 8px 0 0; padding-left: 20px; font-size: 12px; color: #cbd5e1; }}
  .muted {{ color: #94a3b8; font-size: 12px; margin: 8px 0 0; }}
</style>
</head>
<body>
<div class="wrap">
  <h1>RFLaw v4 — Обсерватория доказательного права и механизм-дизайна</h1>
  <div class="sub">Синтез доказательного механизм-дизайна (Tax Trilemma + Бесшовный НК РФ) и Proof-Carrying Legal Decisions (Карри–Ховард) · Zero-CDN, вычислено нативном ядром <code>rf_cli.exe</code> (Lean 4.24.0)</div>

  <div class="kpis">
    <div class="kpi"><div class="lbl">Нарушения NetMonotone (425-ФЗ)</div><div class="val" style="color:#fb7185">{len(arb['cliff_net_monotone_violations'])} обрыва</div><div class="note">Потери чистого дохода на +1 ₽ у 20М и 272.5М</div></div>
    <div class="kpi"><div class="lbl">Нарушения NetMonotone (Бесшовная)</div><div class="val" style="color:#4ade80">{len(arb['seamless_net_monotone_violations'])} (Δ=0)</div><div class="note">Универсальная теорема <code>marginalScale_netMonotone</code></div></div>
    <div class="kpi"><div class="lbl">Пик арбитража дробления 425-ФЗ</div><div class="val" style="color:#fb7185">{arb['peak_full_biz_v2_arbitrage']['net_gain_rub']:,.0f} ₽</div><div class="note">Выручка {arb['peak_full_biz_v2_arbitrage']['rev_rub']:,} ₽, k={arb['peak_full_biz_v2_arbitrage']['optimal_k']} юрлица</div></div>
    <div class="kpi"><div class="lbl">Proof-Carrying + Tamper Defense</div><div class="val" style="color:#4ade80">{pcc['certified_count']} / {pcc['rejected_tamper_attacks']}/{pcc['total_tamper_attacks']}</div><div class="note">Сертификаты с мотивировкой и 100% отсевом подмен</div></div>
  </div>

  <div class="grid2">
    <div class="panel"><h2>1. Пороговый НДС 425-ФЗ vs Бесшовная маржинальная шкала</h2>{svg_curve}</div>
    <div class="panel"><h2>2. «Охотник за арбитражем»: выгода от дробления бизнеса (k=2..4)</h2>{svg_arb}</div>
  </div>

  <div class="panel">
    <h2>3. Интерактивный симулятор Tax Trilemma</h2>
    <div class="sim-grid">
      <div class="sim-box">
        <label>Годовая выручка группы: <b id="simRevLbl">40 000 000 ₽</b></label>
        <input id="simRev" type="range" min="15" max="500" step="1" value="40"/>
        <label style="margin-top:12px">Число юрлиц дробления (k): <b id="simKLbl">2</b></label>
        <input id="simK" type="range" min="1" max="4" step="1" value="2"/>
        <label style="margin-top:12px">Накладные расходы на 1 доп. юрлицо: <b id="simCostLbl">250 000 ₽</b></label>
        <input id="simCost" type="range" min="0" max="1000" step="50" value="250"/>
      </div>
      <div class="sim-box" id="simOut"></div>
    </div>
  </div>

  <div class="panel">
    <h2>4. Proof-Carrying Legal Decisions: сертификаты, мотивировка РФ и тест фальсификации</h2>
    {''.join(pcc_cards)}
  </div>

  <div class="panel">
    <h2>5. Верифицированная сетка Lean <code>rf_cli.exe</code> (15M – 500M ₽)</h2>
    <table>
      <thead><tr><th>Выручка</th><th>НДС 425-ФЗ</th><th>НДС Бесшовный</th><th>Опт. дробление (НДС 425-ФЗ)</th><th>Опт. дробление (Бесшовный)</th><th>Полный режим BIZ_V2 (УСН/ОСНО)</th></tr></thead>
      <tbody>{''.join(table_rows)}</tbody>
    </table>
  </div>
</div>
<script>
function cliffVat(r) {{
  if (r <= 20000000) return 0;
  if (r <= 272500000) return Math.floor(r * 0.05);
  return Math.floor(r * 0.07);
}}
function seamlessVat(r) {{
  let num = Math.max(0, r - 20000000) * 500 + Math.max(0, r - 272500000) * 200;
  return Math.floor(num / 10000);
}}
function fmt(n) {{ return Math.round(n).toLocaleString('ru-RU') + ' ₽'; }}
function updateSim() {{
  const r = Number(document.getElementById('simRev').value) * 1000000;
  const k = Number(document.getElementById('simK').value);
  const cost = Number(document.getElementById('simCost').value) * 1000;
  document.getElementById('simRevLbl').textContent = fmt(r);
  document.getElementById('simKLbl').textContent = String(k);
  document.getElementById('simCostLbl').textContent = fmt(cost);
  const c1 = cliffVat(r), s1 = seamlessVat(r);
  const ck = k * cliffVat(Math.floor(r / k)), sk = k * seamlessVat(Math.floor(r / k));
  const adm = (k - 1) * cost;
  const cg = c1 - ck - adm, sg = s1 - sk - adm;
  document.getElementById('simOut').innerHTML =
    '<div><b>1 юрлицо — 425-ФЗ НДС:</b> ' + fmt(c1) + ' | <b>Бесшовный:</b> ' + fmt(s1) + '</div>' +
    '<div style="margin-top:6px"><b>После дробления на k=' + k + ' (+ ' + fmt(adm) + '):</b> 425-ФЗ = ' + fmt(ck + adm) + ' | Бесшовный = ' + fmt(sk + adm) + '</div>' +
    '<div style="margin-top:8px"><b>Чистая выгода дробления:</b> <span style="color:' + (cg > 0 ? '#fb7185' : '#4ade80') + '">425-ФЗ: ' + fmt(cg) + '</span> · <span style="color:#38bdf8">Бесшовный: ' + fmt(sg) + '</span></div>';
}}
['simRev', 'simK', 'simCost'].forEach(id => document.getElementById(id).addEventListener('input', updateSim));
updateSim();
</script>
</body>
</html>'''
    out_path.write_text(doc, encoding="utf-8")


def main() -> None:
    arb = run_arbitrage_analysis()
    pcc = run_pcc_suite()
    report = {
        "version": "RFLaw v4",
        "arbitrage": arb,
        "proof_carrying": pcc,
    }
    json_path = RES_DIR / "v4_breakthrough_report.json"
    html_path = RES_DIR / "rflaw_observatory.html"
    json_path.write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")
    write_observatory_html(report, html_path)
    print(
        f"V4 BREAKTHROUGH OK: cliff_drops={len(arb['cliff_net_monotone_violations'])}, "
        f"seamless_drops={len(arb['seamless_net_monotone_violations'])}, "
        f"peak_cliff_vat_arb={arb['peak_cliff_vat_arbitrage']['net_gain_rub']} RUB, "
        f"peak_biz_arb={arb['peak_full_biz_v2_arbitrage']['net_gain_rub']} RUB, "
        f"pcc={pcc['certified_count']}+{pcc['hart_escalation_count']}hart, "
        f"tampers_rejected={pcc['rejected_tamper_attacks']}/{pcc['total_tamper_attacks']}"
    )


if __name__ == "__main__":
    main()
