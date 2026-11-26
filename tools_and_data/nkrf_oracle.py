import json
import pathlib
import random
import subprocess
import sys
import time

BASE_DIR = pathlib.Path(__file__).resolve().parent
RES_DIR = BASE_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
CLI_EXE = BASE_DIR.parent / "lean_rf" / ".lake" / "build" / "bin" / "rf_cli.exe"


def st52_round_bp(base_kop: int, rate_bp: int) -> int:
    return (base_kop * rate_bp + 500_000) // 1_000_000


def prog_tax_mil(income_kop: int, brackets, top_bp: int) -> int:
    total = 0
    prev = 0
    for cap, rate in brackets:
        if income_kop <= prev:
            break
        sl = min(income_kop, cap) - prev
        total += sl * rate
        prev = cap
    if income_kop > prev:
        total += (income_kop - prev) * top_bp
    return total


def oracle_ndfl(sal_m: int, b6: int, div: int, kids: int, single: bool):
    if kids == 0:
        m_ded = 0
    elif kids == 1:
        m_ded = 140_000
    elif kids == 2:
        m_ded = 420_000
    else:
        m_ded = 420_000 + (kids - 2) * 600_000
    if single:
        m_ded *= 2

    cum = 0
    ded = 0
    for m in range(1, 13):
        pay = sal_m + (b6 if m == 6 else 0)
        cum += pay
        if cum <= 45_000_000:
            ded += min(m_ded, pay)

    yr_sal = 12 * sal_m + b6
    eff_ded = min(yr_sal, ded)
    base_sal = yr_sal - eff_ded
    t_sal = (prog_tax_mil(base_sal, [(240_000_000, 1300), (500_000_000, 1500), (2_000_000_000, 1800), (5_000_000_000, 2000)], 2200) + 500_000) // 1_000_000
    t_div = (prog_tax_mil(div, [(240_000_000, 1300)], 1500) + 500_000) // 1_000_000
    tot_tax = t_sal + t_div
    tot_inc = yr_sal + div
    net = tot_inc - min(tot_inc, tot_tax * 100)
    return (yr_sal, eff_ded, t_sal, t_div, tot_tax, net)


CFG = {
    2025: dict(vat_ex=6_000_000_000, vat5=25_000_000_000, usn_inc=45_000_000_000, usn_os=20_000_000_000, vat_gen=2000, epvb=275_900_000, mrot15=3_366_000, prio_only=False),
    2026: dict(vat_ex=2_000_000_000, vat5=27_250_000_000, usn_inc=49_050_000_000, usn_os=21_800_000_000, vat_gen=2200, epvb=297_900_000, mrot15=4_063_950, prio_only=True),
}


def oracle_biz(yr: int, obj: int, vat_choice: int, prev: int, cur: int, exp: int, os: int, in_vat: int, emp: int, wage: int, msp: bool, prio: bool, share: int):
    c = CFG[yr]
    keep_usn = (cur <= c["usn_inc"]) and (os <= c["usn_os"])

    if emp == 0 or wage == 0:
        ins_rub = 0
    else:
        msp_ok = msp and ((not c["prio_only"]) or (prio and share >= 7000))
        if msp_ok:
            below = 12 * min(wage, c["mrot15"])
            above = 12 * (wage - min(wage, c["mrot15"]))
            one_mil = below * 3000 + above * 1500
        else:
            w_yr = 12 * wage
            up = min(w_yr, c["epvb"])
            ov = w_yr - up
            one_mil = up * 3000 + ov * 1510
        ins_rub = (emp * one_mil + 500_000) // 1_000_000

    if keep_usn:
        exempt = (prev <= c["vat_ex"]) and (cur <= c["vat_ex"])
        if exempt:
            vat_bp, with_ded = 0, False
        elif vat_choice == 22:
            vat_bp, with_ded = c["vat_gen"], True
        else:
            vat_bp = 700 if (prev > c["vat5"] or cur > c["vat5"]) else 500
            with_ded = False

        out_vat_mil = cur * vat_bp
        vat_mil = max(0, out_vat_mil - in_vat * 10_000) if with_ded else out_vat_mil
        vat_rub = (vat_mil + 500_000) // 1_000_000

        min_trig = False
        if obj == 6:
            direct_rub = (cur * 600 + 500_000) // 1_000_000
        else:
            base = max(0, cur - exp)
            reg_mil = base * 1500
            min_mil = cur * 100
            if min_mil > reg_mil:
                min_trig = True
                direct_rub = (min_mil + 500_000) // 1_000_000
            else:
                direct_rub = (reg_mil + 500_000) // 1_000_000
    else:
        vat_bp = c["vat_gen"]
        out_vat_mil = cur * vat_bp
        vat_mil = max(0, out_vat_mil - in_vat * 10_000)
        vat_rub = (vat_mil + 500_000) // 1_000_000
        min_trig = False
        base = max(0, cur - exp)
        direct_rub = (base * 2500 + 500_000) // 1_000_000

    tot_rub = direct_rub + vat_rub + ins_rub
    net_kop = cur - exp - tot_rub * 100
    return (1 if keep_usn else 0, vat_bp, direct_rub, 1 if min_trig else 0, vat_rub, ins_rub, tot_rub, net_kop)


def oracle_npd(ph: int, co: int):
    tot = ph + co
    if tot <= 240_000_000:
        t = (ph * 400 + co * 600 + 500_000) // 1_000_000
        return (0, t)
    d_ph = 0 if tot == 0 else (ph * 240_000_000) // tot
    d_co = 240_000_000 - d_ph
    t = (d_ph * 400 + d_co * 600 + (tot - 240_000_000) * 1300 + 500_000) // 1_000_000
    return (1, t)


def oracle_hyst(act: bool, q: int, req: bool, rel: bool):
    if rel:
        return (0, 0, 0, 0)
    if not act:
        return (0, q, 0, 0)
    nq = q + 1
    if not req:
        return (1, nq, 0, 0)
    if q >= 12:
        return (0, 0, 0, 0)
    return (1, nq, 1, 12 - q)


def build_profiles():
    rng = random.Random(20261125)
    cmds = []
    expected = []

    # 1. 20,000 NDFL boundary + stratified profiles
    ndfl_edges = [0, 100, 149, 150, 200, 300, 400, 45_000_000 - 100, 45_000_000, 45_000_000 + 100,
                  240_000_000 - 100, 240_000_000, 240_000_000 + 100, 500_000_000, 2_000_000_000, 5_000_000_000, 6_500_000_000]
    for i in range(20_000):
        if i < 4000:
            sal_m = rng.choice([0, 3_750_000, 7_499_900, 7_500_000, 7_500_100, 20_000_000, 41_666_666, 200_000_000, 450_000_000])
            b6 = rng.choice([0, 1, 49, 50, 100, 150, 45_000_000, 45_000_100, 240_000_000])
            div = rng.choice(ndfl_edges)
        else:
            sal_m = rng.randint(0, 600_000_000)
            b6 = rng.randint(0, 100_000_000) if rng.random() < 0.35 else 0
            div = rng.randint(0, 1_200_000_000) if rng.random() < 0.5 else 0
        kids = rng.choice([0, 1, 2, 3, 4])
        single = rng.choice([0, 1])
        cmds.append(f"NDFL\t{sal_m}\t{b6}\t{div}\t{kids}\t{single}")
        expected.append(("NDFL",) + oracle_ndfl(sal_m, b6, div, kids, bool(single)))

    # 2. 25,000 Business profiles (2025/2026 USN + VAT + Ch.34 Insurance)
    biz_caps = [0, 1_000_000_000, 1_999_999_900, 2_000_000_000, 2_000_000_100,
                5_999_999_900, 6_000_000_000, 6_000_000_100,
                25_000_000_000, 25_000_000_100, 27_250_000_000, 27_250_000_100,
                45_000_000_000, 45_000_000_100, 49_050_000_000, 49_050_000_100]
    for i in range(25_000):
        yr = rng.choice([2025, 2026])
        obj = rng.choice([6, 15])
        vc = rng.choice([5, 22])
        if i < 7000:
            prev = rng.choice(biz_caps)
            cur = rng.choice(biz_caps)
            exp = rng.choice([0, cur // 2, (cur * 14) // 15, cur, cur + 1_000_000])
            os = rng.choice([0, 20_000_000_000, 20_000_000_100, 21_800_000_000, 21_800_000_100])
            wage = rng.choice([0, 3_366_000, 4_063_900, 4_063_950, 4_064_000, 10_000_000, 24_825_000, 30_000_000])
            share = rng.choice([0, 6999, 7000, 7001, 10000])
        else:
            prev = rng.randint(0, 52_000_000_000)
            cur = rng.randint(0, 52_000_000_000)
            exp = rng.randint(0, int(cur * 1.05) + 1)
            os = rng.randint(0, 23_000_000_000)
            wage = rng.randint(0, 40_000_000)
            share = rng.randint(0, 10000)
        in_vat = rng.randint(0, max(1, cur // 4))
        emp = rng.choice([0, 1, 5, 20, 100]) if i < 7000 else rng.randint(0, 80)
        msp = rng.choice([0, 1])
        prio = rng.choice([0, 1])
        cmds.append(f"BIZ\t{yr}\t{obj}\t{vc}\t{prev}\t{cur}\t{exp}\t{os}\t{in_vat}\t{emp}\t{wage}\t{msp}\t{prio}\t{share}")
        expected.append(("BIZ",) + oracle_biz(yr, obj, vc, prev, cur, exp, os, in_vat, emp, wage, bool(msp), bool(prio), share))

    # 3. 5,000 NPD profiles
    for i in range(5_000):
        if i < 1500:
            ph = rng.choice([0, 149, 150, 120_000_000, 240_000_000 - 100, 240_000_000, 240_000_100])
            co = rng.choice([0, 149, 150, 120_000_000, 240_000_000 - ph if ph <= 240_000_000 else 0, 100_000_000])
        else:
            ph = rng.randint(0, 300_000_000)
            co = rng.randint(0, 300_000_000)
        cmds.append(f"NPD\t{ph}\t{co}")
        expected.append(("NPD",) + oracle_npd(ph, co))

    # 4. 2,000 Hysteresis checks
    for i in range(2_000):
        act = i % 2
        q = (i // 2) % 18
        req = (i // 36) % 2
        rel = (i // 72) % 2
        cmds.append(f"HYST\t{act}\t{q}\t{req}\t{rel}")
        expected.append(("HYST",) + oracle_hyst(bool(act), q, bool(req), bool(rel)))

    return cmds, expected


def compute_reform_grid():
    """Canonical grid of 2025 -> 2026 SME tax burden shift under 425-FZ."""
    cases = [
        ("Микро-услуги 15M (приор. ОКВЭД)", 6, 5, 1_500_000_000, 400_000_000, 0, 4, 8_000_000, 1, 1, 9000),
        ("УСН-6 25M (попадает под 5% НДС в 2026)", 6, 5, 2_500_000_000, 800_000_000, 0, 6, 8_000_000, 1, 0, 0),
        ("УСН-6 45M (IT-услуги, неприор. МСП теряет льготу)", 6, 5, 4_500_000_000, 1_000_000_000, 0, 10, 12_000_000, 1, 0, 0),
        ("Торговля УСН Д-Р 45M (маржа 15%, 5% НДС без вычета)", 15, 5, 4_500_000_000, 3_825_000_000, 600_000_000, 8, 7_000_000, 1, 0, 0),
        ("Торговля УСН Д-Р 45M (маржа 15%, 20/22% НДС С вычетом)", 15, 22, 4_500_000_000, 3_825_000_000, 600_000_000, 8, 7_000_000, 1, 0, 0),
        ("Средний УСН 120M (5% НДС, 20 сотрудников)", 6, 5, 12_000_000_000, 5_000_000_000, 500_000_000, 20, 10_000_000, 1, 0, 4000),
        ("Крупный УСН 300M (7% НДС, маржа 25%)", 15, 7, 30_000_000_000, 22_500_000_000, 3_000_000_000, 35, 11_000_000, 1, 1, 8000),
        ("Предельный 470M (2025 слет на ОСНО -> 2026 удержан УСН!)", 6, 5, 47_000_000_000, 30_000_000_000, 0, 40, 10_000_000, 1, 1, 8000),
    ]
    rows = []
    for label, obj, vc, rev, exp, invat, emp, wage, msp, prio, share in cases:
        r25 = oracle_biz(2025, obj, vc, rev, rev, exp, 0, invat, emp, wage, bool(msp), bool(prio), share)
        r26 = oracle_biz(2026, obj, vc, rev, rev, exp, 0, invat, emp, wage, bool(msp), bool(prio), share)
        rows.append({
            "case": label,
            "revenue_rub": rev // 100,
            "tax_2025_rub": r25[6],
            "tax_2026_rub": r26[6],
            "delta_rub": r26[6] - r25[6],
            "delta_pct": round(100.0 * (r26[6] - r25[6]) / max(1, r25[6]), 2),
            "vat_2025_bp": r25[1],
            "vat_2026_bp": r26[1],
            "usn_2025": bool(r25[0]),
            "usn_2026": bool(r26[0]),
        })
    return rows


def main():
    if not CLI_EXE.exists():
        print(f"ERROR: Lean CLI binary not found at {CLI_EXE}. Run lake build first.", file=sys.stderr)
        sys.exit(1)

    t0 = time.perf_counter()
    cmds, expected = build_profiles()
    t_gen = time.perf_counter() - t0

    payload = "\n".join(cmds) + "\n"
    t1 = time.perf_counter()
    proc = subprocess.run(
        [str(CLI_EXE), "batch"],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    t_lean = time.perf_counter() - t1

    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(lines) == len(expected), f"Line count mismatch: got {len(lines)} expected {len(expected)}"

    counts_by_kind = {"NDFL": 0, "BIZ": 0, "NPD": 0, "HYST": 0}
    mismatches = []
    for idx, (ln, exp) in enumerate(zip(lines, expected)):
        parts = ln.split("\t")
        kind = parts[0]
        parsed = (kind,) + tuple(int(x) for x in parts[1:])
        counts_by_kind[kind] = counts_by_kind.get(kind, 0) + 1
        if parsed != exp and len(mismatches) < 20:
            mismatches.append({"idx": idx, "cmd": cmds[idx], "lean": parsed, "oracle": exp})

    total_checked = len(lines)
    mismatch_count = sum(
        1 for ln, exp in zip(lines, expected)
        if ((ln.split("\t")[0],) + tuple(int(x) for x in ln.split("\t")[1:])) != exp
    )

    grid = compute_reform_grid()
    res = {
        "total_profiles": total_checked,
        "counts_by_kind": counts_by_kind,
        "mismatch_count": mismatch_count,
        "match_rate_pct": round(100.0 * (total_checked - mismatch_count) / total_checked, 4),
        "mismatches_sample": mismatches,
        "timing_sec": {"python_gen_and_oracle": round(t_gen, 3), "lean_native_rf_cli": round(t_lean, 3)},
        "throughput_profiles_per_sec": round(total_checked / max(0.001, t_lean), 1),
        "reform_2025_2026_grid": grid,
    }
    out_file = RES_DIR / "exp2_diff_results.json"
    out_file.write_text(json.dumps(res, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"EXP2 DIFF TEST: {total_checked} profiles | mismatches={mismatch_count} | rf_cli={t_lean:.3f}s ({res['throughput_profiles_per_sec']} prof/s)")
    if mismatches:
        print("FIRST MISMATCH:", mismatches[0])
        sys.exit(2)


if __name__ == "__main__":
    main()
