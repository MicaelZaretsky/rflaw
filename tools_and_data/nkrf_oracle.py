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

    # Matches Lean NKRF/NDFL.lean annualChildDedByMonths: accumulates monthly right while cum <= 450,000 RUB,
    # assuming ongoing employment within the tax period; clamped by total annual salary at the end.
    cum = 0
    entitled = 0
    had_zero_pay_carry = False
    for m in range(1, 13):
        pay = sal_m + (b6 if m == 6 else 0)
        cum += pay
        if cum <= 45_000_000:
            if pay < m_ded and m_ded > 0:
                had_zero_pay_carry = True
            entitled += m_ded

    yr_sal = 12 * sal_m + b6
    eff_ded = min(yr_sal, entitled)
    base_sal = yr_sal - eff_ded
    t_sal = (prog_tax_mil(base_sal, [(240_000_000, 1300), (500_000_000, 1500), (2_000_000_000, 1800), (5_000_000_000, 2000)], 2200) + 500_000) // 1_000_000
    t_div = (prog_tax_mil(div, [(240_000_000, 1300)], 1500) + 500_000) // 1_000_000
    tot_tax = t_sal + t_div
    tot_inc = yr_sal + div
    net = tot_inc - min(tot_inc, tot_tax * 100)
    return (yr_sal, eff_ded, t_sal, t_div, tot_tax, net), had_zero_pay_carry


CFG = {
    2025: dict(vat_ex=6_000_000_000, vat5=25_000_000_000, usn_inc=45_000_000_000, usn_os=20_000_000_000, vat_gen=2000, epvb=275_900_000, mrot15=3_366_000, prio_only=False),
    2026: dict(vat_ex=2_000_000_000, vat5=27_250_000_000, usn_inc=49_050_000_000, usn_os=21_800_000_000, vat_gen=2200, epvb=297_900_000, mrot15=4_063_950, prio_only=True),
}


def _general_month_mil(wage: int, cum_before: int, epvb: int) -> int:
    rem = epvb - min(cum_before, epvb)
    in_epvb = min(wage, rem)
    over = wage - in_epvb
    return in_epvb * 3000 + over * 1510


def _msp_month_mil(wage: int, cum_before: int, epvb: int, mrot15: int) -> int:
    rem = epvb - min(cum_before, epvb)
    in_epvb = min(wage, rem)
    under_mrot = min(wage, mrot15)
    over_mrot = wage - under_mrot
    under_in = min(under_mrot, in_epvb)
    under_over = under_mrot - under_in
    return under_in * 3000 + under_over * 1510 + over_mrot * 1500


def oracle_biz_v2(yr: int, obj: int, vat_choice: int, prev: int, cur: int, exp: int, os: int, in_vat: int, emp: int, wage: int, msp: bool, prio: bool, share: int):
    c = CFG[yr]
    g1, g_rem = cur // 12, cur % 12
    e1, e_rem = exp // 12, exp % 12
    v1, v_rem = in_vat // 12, in_vat % 12
    months = [
        (g1 + g_rem if i == 11 else g1, e1 + e_rem if i == 11 else e1, v1 + v_rem if i == 11 else v1, os)
        for i in range(12)
    ]

    if emp == 0 or wage == 0:
        ins_emp = 0
    else:
        msp_ok = msp and ((not c["prio_only"]) or (prio and share >= 7000))
        cum_w = 0
        ins_emp = 0
        for _ in range(12):
            one_mil = _msp_month_mil(wage, cum_w, c["epvb"], c["mrot15"]) if msp_ok else _general_month_mil(wage, cum_w, c["epvb"])
            ins_emp += (emp * one_mil + 5000) // 10_000
            cum_w += wage

    total_ins = ins_emp
    payroll_m = emp * wage
    ins_approx = ins_emp // 12
    ins_rem = ins_emp % 12

    still_usn = True
    loss_m = 0
    vat_active = prev > c["vat_ex"]
    vat7_active = prev > c["vat5"]
    cum_usn = 0
    usn_net = 0
    usn_exp = 0
    osno_net = 0
    osno_exp = 0
    vat_pay_kop = 0
    tot_gross = 0
    tot_nonwage = 0
    tot_payroll = 0
    last_vat_bps = 0

    for idx, (g_m, e_m, v_m, o_m) in enumerate(months):
        mno = idx + 1
        ins_this = ins_approx + ins_rem if mno == 12 else ins_approx
        exp_base = e_m + payroll_m + ins_this
        if not still_usn:
            v_pre = c["vat_gen"]
        elif not vat_active:
            v_pre = 0
        elif vat_choice == 22:
            v_pre = c["vat_gen"]
        else:
            v_pre = 700 if vat7_active else 500

        net_pre = g_m
        lost_now = still_usn and ((cum_usn + net_pre > c["usn_inc"]) or (o_m > c["usn_os"]))
        if still_usn and not lost_now:
            with_ded = vat_active and (vat_choice == 22)
            net_rev = g_m
            out_vat = (net_rev * v_pre + 5000) // 10_000
            ded_vat = v_m if with_ded else 0
            pay_vat = max(0, out_vat - ded_vat)
            next_cum = cum_usn + net_rev
            vat_active = vat_active or (next_cum > c["vat_ex"])
            vat7_active = vat7_active or (next_cum > c["vat5"])
            cum_usn = next_cum
            usn_net += net_rev
            usn_exp += exp_base
            vat_pay_kop += pay_vat
            tot_gross += g_m
            tot_nonwage += e_m
            tot_payroll += payroll_m
            last_vat_bps = v_pre
        else:
            v_osno = c["vat_gen"]
            net_rev = g_m
            out_vat = (net_rev * v_osno + 5000) // 10_000
            pay_vat = max(0, out_vat - v_m)
            still_usn = False
            if loss_m == 0:
                loss_m = mno
            osno_net += net_rev
            osno_exp += exp_base
            vat_pay_kop += pay_vat
            tot_gross += g_m
            tot_nonwage += e_m
            tot_payroll += payroll_m
            last_vat_bps = v_osno

    if usn_net == 0:
        usn_rub, min_trig = 0, False
    elif obj == 6:
        raw_u = st52_round_bp(usn_net, 600)
        ins_rub_ded = (total_ins + 50) // 100
        if emp > 0:
            usn_rub = raw_u - min(ins_rub_ded, raw_u // 2)
        else:
            usn_rub = raw_u - min(ins_rub_ded, raw_u)
        min_trig = False
    else:
        base_u = max(0, usn_net - usn_exp)
        if usn_net * 100 > base_u * 1500:
            usn_rub, min_trig = st52_round_bp(usn_net, 100), True
        else:
            usn_rub, min_trig = st52_round_bp(base_u, 1500), False

    profit_base = max(0, osno_net - osno_exp)
    profit_rub = st52_round_bp(profit_base, 2500)
    vat_rub = (vat_pay_kop + 50) // 100
    ins_rub = (total_ins + 50) // 100
    tot_burden = usn_rub + profit_rub + vat_rub + ins_rub
    net_kop = tot_gross - tot_nonwage - tot_payroll - (usn_rub + profit_rub) * 100 - vat_pay_kop - total_ins
    return (
        1 if still_usn else 0,
        loss_m,
        last_vat_bps,
        usn_net,
        osno_net,
        usn_rub,
        profit_rub,
        1 if min_trig else 0,
        vat_pay_kop,
        vat_rub,
        total_ins,
        ins_rub,
        tot_burden,
        net_kop,
    )


def oracle_npd_v2(ph: int, co: int):
    cum = 0
    ph_npd = 0
    co_npd = 0
    exc = 0
    lost = False
    for kind, amt in (("F", ph), ("L", co)):
        if lost or (cum + amt > 240_000_000):
            lost = True
            exc += amt
        else:
            if kind == "F":
                ph_npd += amt
            else:
                co_npd += amt
        cum += amt
    npd_rub = (ph_npd * 400 + co_npd * 600 + 500_000) // 1_000_000
    ndfl_rub = st52_round_bp(exc, 1300)
    return (1 if lost else 0, ph_npd + co_npd, exc, npd_rub, ndfl_rub, npd_rub + ndfl_rub)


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
    ndfl_zero_carry = 0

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
        ndfl_res, carry = oracle_ndfl(sal_m, b6, div, kids, bool(single))
        if carry:
            ndfl_zero_carry += 1
        expected.append(("NDFL",) + ndfl_res)

    # 2. 25,000 Business profiles (2025/2026 monthly USN + VAT + Ch.34 Insurance via BIZ_V2)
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
        cmds.append(f"BIZ_V2\t{yr}\t{obj}\t{vc}\tEXC\t{prev}\tUNIFORM:{cur}:{exp}:{in_vat}:{os}\t{emp}\t{wage}\t0\t{msp}\t{prio}\t{share}")
        expected.append(("BIZ_V2",) + oracle_biz_v2(yr, obj, vc, prev, cur, exp, os, in_vat, emp, wage, bool(msp), bool(prio), share))

    # 3. 5,000 chronological NPD profiles via NPD_V2
    for i in range(5_000):
        if i < 1500:
            ph = rng.choice([0, 149, 150, 120_000_000, 240_000_000 - 100, 240_000_000, 240_000_100])
            co = rng.choice([0, 149, 150, 120_000_000, 240_000_000 - ph if ph <= 240_000_000 else 0, 100_000_000])
        else:
            ph = rng.randint(0, 300_000_000)
            co = rng.randint(0, 300_000_000)
        cmds.append(f"NPD_V2\tF:{ph};L:{co}")
        expected.append(("NPD_V2",) + oracle_npd_v2(ph, co))

    # 4. 2,000 Hysteresis checks
    for i in range(2_000):
        act = i % 2
        q = (i // 2) % 18
        req = (i // 36) % 2
        rel = (i // 72) % 2
        cmds.append(f"HYST\t{act}\t{q}\t{req}\t{rel}")
        expected.append(("HYST",) + oracle_hyst(bool(act), q, bool(req), bool(rel)))

    return cmds, expected, ndfl_zero_carry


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
        r25 = oracle_biz_v2(2025, obj, vc, rev, rev, exp, 0, invat, emp, wage, bool(msp), bool(prio), share)
        r26 = oracle_biz_v2(2026, obj, vc, rev, rev, exp, 0, invat, emp, wage, bool(msp), bool(prio), share)
        rows.append({
            "case": label,
            "revenue_rub": rev // 100,
            "tax_2025_rub": r25[12],
            "tax_2026_rub": r26[12],
            "delta_rub": r26[12] - r25[12],
            "delta_pct": round(100.0 * (r26[12] - r25[12]) / max(1, r25[12]), 2),
            "vat_2025_bp": r25[2],
            "vat_2026_bp": r26[2],
            "usn_2025": bool(r25[0]),
            "usn_2026": bool(r26[0]),
        })
    return rows


def main():
    if not CLI_EXE.exists():
        print(f"ERROR: Lean CLI binary not found at {CLI_EXE}. Run lake build first.", file=sys.stderr)
        sys.exit(1)

    t0 = time.perf_counter()
    cmds, expected, ndfl_zero_carry = build_profiles()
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

    counts_by_kind = {"NDFL": 0, "BIZ_V2": 0, "NPD_V2": 0, "HYST": 0}
    mismatches = []
    unknown_cmds = 0
    for idx, (ln, exp) in enumerate(zip(lines, expected)):
        parts = ln.split("\t")
        kind = parts[0]
        if kind == "ERR":
            unknown_cmds += 1
            if len(mismatches) < 20:
                mismatches.append({"idx": idx, "cmd": cmds[idx], "lean": ln, "oracle": exp})
            continue
        parsed = (kind,) + tuple(int(x) for x in parts[1:])
        counts_by_kind[kind] = counts_by_kind.get(kind, 0) + 1
        if parsed != exp and len(mismatches) < 20:
            mismatches.append({"idx": idx, "cmd": cmds[idx], "lean": parsed, "oracle": exp})

    total_checked = len(lines)
    mismatch_count = unknown_cmds + sum(
        1 for ln, exp in zip(lines, expected)
        if not ln.startswith("ERR") and ((ln.split("\t")[0],) + tuple(int(x) for x in ln.split("\t")[1:])) != exp
    )

    grid = compute_reform_grid()
    res = {
        "total_profiles": total_checked,
        "counts_by_kind": counts_by_kind,
        "unknown_cmd_count": unknown_cmds,
        "ndfl_zero_month_carry_cases": ndfl_zero_carry,
        "ndfl_legal_assumption": "annualChildDedByMonths assumes uninterrupted employment in months with 0 salary until cumulative salary reaches 450,000 RUB",
        "mismatch_count": mismatch_count,
        "match_rate_pct": round(100.0 * (total_checked - mismatch_count) / total_checked, 4),
        "mismatches_sample": mismatches,
        "timing_sec": {"python_gen_and_oracle": round(t_gen, 3), "lean_native_rf_cli": round(t_lean, 3)},
        "throughput_profiles_per_sec": round(total_checked / max(0.001, t_lean), 1),
        "reform_2025_2026_grid": grid,
    }
    out_file = RES_DIR / "exp2_diff_results.json"
    out_file.write_text(json.dumps(res, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"EXP2 DIFF TEST: {total_checked} profiles | unknown={unknown_cmds} | mismatches={mismatch_count} | ndfl_carry={ndfl_zero_carry} | rf_cli={t_lean:.3f}s ({res['throughput_profiles_per_sec']} prof/s)")
    if mismatches:
        print("FIRST MISMATCH:", mismatches[0])
        sys.exit(2)


if __name__ == "__main__":
    main()
