import json
import os
import pathlib
import re
import subprocess
import sys

try:
    import z3
except ImportError:
    z3 = None

BASE_DIR = pathlib.Path(__file__).resolve().parent
CORPORA_DIR = BASE_DIR / "corpora"
RES_DIR = BASE_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
_CLI_BIN = "rf_cli.exe" if os.name == "nt" else "rf_cli"
CLI_EXE = BASE_DIR.parent / "lean_rf" / ".lake" / "build" / "bin" / _CLI_BIN


def require_z3():
    if z3 is None:
        raise RuntimeError("Optional dependency 'z3-solver' is not installed. Run: pip install z3-solver")


# --- 1. Minimal Python mirror of DSL formula parser to translate .rflaw into Z3 AST ---
def tokenize_formula(src: str):
    tokens = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
        elif c in ("(", ")", ","):
            tokens.append(("SYM", c))
            i += 1
        elif c == '"':
            j = src.find('"', i + 1)
            if j == -1:
                raise ValueError("Unclosed string literal")
            tokens.append(("STR", src[i + 1 : j]))
            i = j + 1
        elif src[i : i + 2] in ("<=", ">=", "!="):
            tokens.append(("OP", src[i : i + 2]))
            i += 2
        elif c in ("<", ">", "="):
            tokens.append(("OP", c))
            i += 1
        elif c == "-" and i + 1 < n and src[i + 1].isdigit():
            j = i + 1
            while j < n and src[j].isdigit():
                j += 1
            tokens.append(("INT", int(src[i:j])))
            i = j
        elif c.isdigit():
            j = i
            while j < n and src[j].isdigit():
                j += 1
            tokens.append(("INT", int(src[i:j])))
            i = j
        elif c.isalpha() or c in ("_", "."):
            j = i
            while j < n and (src[j].isalnum() or src[j] in ("_", ".", "-")):
                j += 1
            w = src[i:j]
            if w in ("И", "AND"):
                tokens.append(("AND", w))
            elif w in ("ИЛИ", "OR"):
                tokens.append(("OR", w))
            elif w in ("НЕ", "NOT"):
                tokens.append(("NOT", w))
            elif w in ("ИСТИНА", "TRUE"):
                tokens.append(("TRUE", w))
            elif w in ("ЛОЖЬ", "FALSE"):
                tokens.append(("FALSE", w))
            elif w in ("ХАРТ", "HART"):
                tokens.append(("HART", w))
            else:
                tokens.append(("IDENT", w))
            i = j
        else:
            raise ValueError(f"Unexpected char in formula: {c!r}")
    return tokens


class FormulaParser:
    def __init__(self, tokens):
        self.toks = tokens
        self.pos = 0

    def peek(self):
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def consume(self):
        t = self.toks[self.pos]
        self.pos += 1
        return t

    def parse_or(self):
        lhs = self.parse_and()
        while self.peek() and self.peek()[0] == "OR":
            self.consume()
            rhs = self.parse_and()
            lhs = ("OR", lhs, rhs)
        return lhs

    def parse_and(self):
        lhs = self.parse_unary()
        while self.peek() and self.peek()[0] == "AND":
            self.consume()
            rhs = self.parse_unary()
            lhs = ("AND", lhs, rhs)
        return lhs

    def parse_unary(self):
        if self.peek() and self.peek()[0] == "NOT":
            self.consume()
            return ("NOT", self.parse_unary())
        return self.parse_atom()

    def parse_atom(self):
        t = self.peek()
        if not t:
            raise ValueError("Unexpected EOF")
        if t == ("SYM", "("):
            self.consume()
            inner = self.parse_or()
            if self.consume() != ("SYM", ")"):
                raise ValueError("Expected )")
            return inner
        if t[0] == "TRUE":
            self.consume()
            return ("TT",)
        if t[0] == "FALSE":
            self.consume()
            return ("FF",)
        if t[0] == "HART":
            self.consume()
            assert self.consume() == ("SYM", "(")
            c = self.consume()[1]
            assert self.consume() == ("SYM", ",")
            r = self.consume()[1]
            assert self.consume() == ("SYM", ")")
            return ("HART", c, r)
        if t[0] == "IDENT":
            v = self.consume()[1]
            nxt = self.peek()
            if nxt and nxt[0] == "OP":
                op = self.consume()[1]
                rhs = self.consume()[1]
                return ("CMP", v, op, rhs)
            return ("BVAR", v)
        raise ValueError(f"Unexpected token {t}")


def parse_formula(src: str):
    toks = tokenize_formula(src)
    p = FormulaParser(toks)
    res = p.parse_or()
    if p.pos != len(toks):
        raise ValueError("Trailing tokens")
    return res


def parse_effect(src: str):
    t = src.strip()
    m = re.match(r"^([А-ЯЁA-Z_]+)\((.*)\)$", t)
    if not m:
        raise ValueError(f"Bad effect: {t}")
    kind, inner = m.group(1), m.group(2)
    parts = [x.strip() for x in inner.split(",")]
    if kind == "ОБЯЗАН":
        return ("obligatory", parts[0], parts[1])
    if kind == "ЗАПРЕЩЕНО":
        return ("forbidden", parts[0], parts[1])
    if kind == "ПРАВО":
        return ("citizenRight", parts[0], parts[1])
    if kind == "ВПРАВЕ_ОРГАН":
        return ("officialPower", parts[0], parts[1])
    if kind == "СТАВКА":
        return ("taxRate", parts[0], int(parts[1]))
    if kind == "СДЕЛКА":
        val = ",".join(parts[1:]).strip()
        return ("civilSanction", parts[0], val)
    raise ValueError(f"Unknown effect kind: {kind}")


def effects_conflict(e1, e2):
    k1, k2 = e1[0], e2[0]
    if {k1, k2} == {"obligatory", "forbidden"} and e1[1] == e2[1] and e1[2] == e2[2]:
        return "DEONTIC_DEADLOCK"
    if {k1, k2} == {"citizenRight", "forbidden"} and e1[1] == e2[1] and e1[2] == e2[2]:
        return "RIGHT_VS_PROHIBITION"
    if {k1, k2} == {"officialPower", "forbidden"} and e1[1] == e2[1] and e1[2] == e2[2]:
        return "DEONTIC_DEADLOCK"
    if k1 == "taxRate" and k2 == "taxRate" and e1[1] == e2[1] and e1[2] != e2[2]:
        return "RATE_COLLISION"
    if k1 == "civilSanction" and k2 == "civilSanction" and e1[1] == e2[1] and e1[2] != e2[2]:
        return "VALIDITY_COLLISION"
    return None


def parse_rflaw_file(path: pathlib.Path):
    txt = path.read_text(encoding="utf-8")
    cards = []
    cur = []
    for ln in txt.splitlines():
        if ln.strip() == "---":
            if cur:
                cards.append("\n".join(cur))
                cur = []
        else:
            cur.append(ln)
    if cur:
        cards.append("\n".join(cur))

    norms = []
    for card in cards:
        lines = [
            l.strip()
            for l in card.splitlines()
            if l.strip() and not l.strip().startswith(("#", "//", "--"))
        ]
        if not lines:
            continue
        kvs = {}
        for ln in lines:
            k, v = ln.split(":", 1)
            kvs[k.strip()] = v.strip()
        prem = parse_formula(kvs.get("ЕСЛИ", "ИСТИНА"))
        exc_raw = kvs.get("КРОМЕ", "НЕТ")
        excs = [] if exc_raw in ("НЕТ", "ПУСТО", "") else [parse_formula(x.strip()) for x in exc_raw.split(";") if x.strip()]
        norms.append(
            {
                "normId": kvs["НОРМА"],
                "kind": kvs.get("ВИД", "ФЗ"),
                "regime": kvs.get("РЕЖИМ", "ОБЩИЙ_5ФЗ"),
                "published": kvs.get("ОПУБЛИКОВАН", "НЕТ"),
                "declaredEffective": kvs.get("ВСТУПАЕТ", "НЕТ"),
                "minyust": kvs.get("МИНЮСТ", "НЕТ"),
                "scope": kvs.get("ВЕДЕНИЕ", "ФЕДЕРАЛЬНОЕ"),
                "normClass": kvs.get("КЛАСС", "РАСЧЕТНАЯ"),
                "premise": prem,
                "exceptions": excs,
                "effect": parse_effect(kvs["ТО"]),
                "has_hart_syntax": ("ХАРТ(" in kvs.get("ЕСЛИ", "")) or ("ХАРТ(" in exc_raw),
            }
        )
    return norms


# --- 2. Strong Kleene 3-valued logic encoding into Z3 ---
def collect_vars(ast, bvars: set, ivars: set):
    tag = ast[0]
    if tag == "BVAR":
        bvars.add(ast[1])
    elif tag == "CMP":
        ivars.add(ast[1])
    elif tag == "NOT":
        collect_vars(ast[1], bvars, ivars)
    elif tag in ("AND", "OR"):
        collect_vars(ast[1], bvars, ivars)
        collect_vars(ast[2], bvars, ivars)


def z3_trival(ast, z3_bools, z3_ints):
    tag = ast[0]
    if tag == "TT":
        return z3.BoolVal(True), z3.BoolVal(False)
    if tag == "FF":
        return z3.BoolVal(False), z3.BoolVal(True)
    if tag == "BVAR":
        b = z3_bools[ast[1]]
        return b, z3.Not(b)
    if tag == "CMP":
        v = z3_ints[ast[1]]
        op, c = ast[2], ast[3]
        if op == "<":
            expr = v < c
        elif op == "<=":
            expr = v <= c
        elif op == ">":
            expr = v > c
        elif op == ">=":
            expr = v >= c
        elif op == "=":
            expr = v == c
        elif op == "!=":
            expr = v != c
        else:
            raise ValueError(op)
        return expr, z3.Not(expr)
    if tag == "HART":
        return z3.BoolVal(False), z3.BoolVal(False)
    if tag == "NOT":
        t, f = z3_trival(ast[1], z3_bools, z3_ints)
        return f, t
    if tag == "AND":
        t1, f1 = z3_trival(ast[1], z3_bools, z3_ints)
        t2, f2 = z3_trival(ast[2], z3_bools, z3_ints)
        return z3.And(t1, t2), z3.Or(f1, f2)
    if tag == "OR":
        t1, f1 = z3_trival(ast[1], z3_bools, z3_ints)
        t2, f2 = z3_trival(ast[2], z3_bools, z3_ints)
        return z3.Or(t1, t2), z3.And(f1, f2)
    raise ValueError(tag)


def z3_norm_triggered(norm, z3_bools, z3_ints):
    prem_t, _ = z3_trival(norm["premise"], z3_bools, z3_ints)
    exc_falses = [z3_trival(e, z3_bools, z3_ints)[1] for e in norm["exceptions"]]
    if exc_falses:
        return z3.And(prem_t, *exc_falses)
    return prem_t


def run_rf_cli(lines: list[str]) -> list[str]:
    if not CLI_EXE.exists():
        raise FileNotFoundError(
            f"Native Lean binary not found: {CLI_EXE}. Build it first with: cd lean_rf && lake build"
        )
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run(
        [str(CLI_EXE), "batch"],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    return [ln for ln in proc.stdout.splitlines() if ln.strip()]


def model_to_cli_env(model, z3_bools, z3_ints):
    b_parts = []
    for k, var in sorted(z3_bools.items()):
        val = model.eval(var, model_completion=True)
        b_parts.append(f"{k}={'1' if z3.is_true(val) else '0'}")
    i_parts = []
    for k, var in sorted(z3_ints.items()):
        val = model.eval(var, model_completion=True)
        i_parts.append(f"{k}={val.as_long()}")
    return (";".join(b_parts) if b_parts else "NONE"), (";".join(i_parts) if i_parts else "NONE")


def analyze_corpus(path: pathlib.Path, audit_dates: list[str]):
    norms = parse_rflaw_file(path)
    bvars, ivars = set(), set()
    for n in norms:
        collect_vars(n["premise"], bvars, ivars)
        for e in n["exceptions"]:
            collect_vars(e, bvars, ivars)
    z3_bools = {k: z3.Bool(k) for k in sorted(bvars)}
    z3_ints = {k: z3.Int(k) for k in sorted(ivars)}

    # 1. Dead norms & Hart-boundary analysis
    dead_norms = []
    hart_norms = []
    for n in norms:
        s = z3.Solver()
        s.add(z3_norm_triggered(n, z3_bools, z3_ints))
        res = s.check()
        if res == z3.unsat:
            if n["has_hart_syntax"]:
                hart_norms.append(n["normId"])
            else:
                dead_norms.append(n["normId"])

    # 2. Temporal blankets & PP96 v2 via Lean CLI
    date_audits = {}
    cli_blanket_cmds = [f"CHECK_BLANKETS\t{path}\t{dt}" for dt in audit_dates]
    blanket_outs = run_rf_cli(cli_blanket_cmds)
    for dt, out in zip(audit_dates, blanket_outs):
        cols = out.split("\t")
        n_count = int(cols[1])
        b_count = int(cols[2])
        b_items = [] if cols[3] == "NONE" else cols[3].split(";")
        pp_items = [] if cols[4] == "NONE" else cols[4].split(";")
        pp_summary = []
        false_pos_calc_no_term = 0
        for item in pp_items:
            nid, ncls, flags_s = item.split(":", 2)
            flags = [] if flags_s == "NONE" else flags_s.split(",")
            if ncls == "РАСЧЕТНАЯ" and "PP96_NO_TERM" in flags:
                false_pos_calc_no_term += 1
            if flags:
                pp_summary.append({"normId": nid, "normClass": ncls, "flags": flags})
        date_audits[dt] = {
            "total_norms": n_count,
            "broken_blankets_count": b_count,
            "broken_blankets": b_items,
            "pp96_flagged_norms": pp_summary,
            "calc_no_term_false_positives": false_pos_calc_no_term,
        }

    # 3. Conflict search with Z3 + Certification in Lean rf_cli.exe
    # For the primary active date (audit_dates[0]), check all pairs with conflicting effects
    primary_date = audit_dates[0]
    candidate_pairs = []
    for i in range(len(norms)):
        for j in range(i + 1, len(norms)):
            n1, n2 = norms[i], norms[j]
            ck = effects_conflict(n1["effect"], n2["effect"])
            if not ck:
                continue
            s = z3.Solver()
            s.add(z3_norm_triggered(n1, z3_bools, z3_ints))
            s.add(z3_norm_triggered(n2, z3_bools, z3_ints))
            if s.check() == z3.sat:
                m = s.model()
                b_str, i_str = model_to_cli_env(m, z3_bools, z3_ints)
                candidate_pairs.append((n1["normId"], n2["normId"], ck, b_str, i_str))

    certified_conflicts = []
    resolved_by_hierarchy = []
    if candidate_pairs:
        verify_cmds = [
            f"VERIFY_CONFLICT\t{path}\t{primary_date}\t{b_str}\t{i_str}"
            for _, _, _, b_str, i_str in candidate_pairs
        ]
        verify_outs = run_rf_cli(verify_cmds)
        for (id1, id2, ck, b_str, i_str), out in zip(candidate_pairs, verify_outs):
            cols = out.split("\t")
            cnt = int(cols[1])
            c_list = [] if cols[2] == "NONE" else cols[2].split(";")
            pair_tag_a = f"{id1}:{id2}:{ck}"
            pair_tag_b = f"{id2}:{id1}:{ck}"
            if pair_tag_a in c_list or pair_tag_b in c_list:
                certified_conflicts.append(
                    {
                        "norm1": id1,
                        "norm2": id2,
                        "kind": ck,
                        "date": primary_date,
                        "witness_bools": b_str,
                        "witness_ints": i_str,
                        "lean_status": "LEAN_CERTIFIED",
                    }
                )
            else:
                resolved_by_hierarchy.append(
                    {
                        "norm1": id1,
                        "norm2": id2,
                        "potential_kind": ck,
                        "date": primary_date,
                        "lean_triggered": cols[3],
                        "lean_winners": cols[4],
                        "resolution": "Resolved by hierarchy/temporal/scope rules in Lean kernel",
                    }
                )

    return {
        "corpus": path.name,
        "norms_count": len(norms),
        "dead_unsat_norms": dead_norms,
        "open_texture_hart_norms": hart_norms,
        "primary_date": primary_date,
        "certified_conflicts": certified_conflicts,
        "resolved_conflicts_by_hierarchy": resolved_by_hierarchy,
        "date_audits": date_audits,
    }


def check_usn_nds_coverage_gaps(path: pathlib.Path):
    """Z3 domain coverage / gap check on USN+VAT scale 0..600M RUB."""
    norms = parse_rflaw_file(path)
    target_ids = {
        "НК-145-освоб-2026",
        "НК-164-п8-ставка5-2026",
        "НК-164-п8-ставка7-2026",
        "НК-346.13-лимит-УСН",
    }
    selected = [n for n in norms if n["normId"] in target_ids]
    bvars, ivars = set(), set()
    for n in selected:
        collect_vars(n["premise"], bvars, ivars)
        for e in n["exceptions"]:
            collect_vars(e, bvars, ivars)
    z3_bools = {k: z3.Bool(k) for k in sorted(bvars)}
    z3_ints = {k: z3.Int(k) for k in sorted(ivars)}

    def find_gap(chosen_reduced_vat: bool):
        s = z3.Solver()
        s.add(z3_bools["режимУСН"] == True)
        s.add(z3_bools["подакциз"] == False)
        s.add(z3_bools["выбранПонижНДС"] == chosen_reduced_vat)
        s.add(z3_ints["доходПредГод"] == z3_ints["доходТекГод"])
        s.add(z3_ints["доходТекГод"] >= 0)
        s.add(z3_ints["доходТекГод"] <= 60_000_000_000)
        for n in selected:
            s.add(z3.Not(z3_norm_triggered(n, z3_bools, z3_ints)))
        if s.check() == z3.sat:
            m = s.model()
            return {"gap_found": True, "witness_income_kop": m.eval(z3_ints["доходТекГод"]).as_long()}
        return {"gap_found": False}

    return {
        "with_reduced_vat_choice_5_7": find_gap(True),
        "with_standard_vat_choice_22": find_gap(False),
    }


def scan_tax_cliffs_v2():
    """Verify exact 1-ruble cliffs in v2 tax engine using rf_cli.exe."""
    checks = [
        ("NDFL_450k_child_ded", "NDFL\t7500000\t0\t0\t3\t0", "NDFL\t7500000\t100\t0\t3\t0", 1),
        (
            "USN_VAT_20M_425FZ_2026",
            "BIZ_V2\t2026\t6\t5\tEXC\t2000000000\tUNIFORM:1800000000:1000000000:0:0\t0\t0\t0\t1\t0\t0",
            "BIZ_V2\t2026\t6\t5\tEXC\t2000000100\tUNIFORM:1800000000:1000000000:0:0\t0\t0\t0\t1\t0\t0",
            2,
        ),
        (
            "MSP_OKVED_70_2026",
            "BIZ_V2\t2026\t6\t5\tEXC\t1000000000\tUNIFORM:1000000000:500000000:0:0\t20\t10000000\t0\t1\t1\t7000",
            "BIZ_V2\t2026\t6\t5\tEXC\t1000000000\tUNIFORM:1000000000:500000000:0:0\t20\t10000000\t0\t1\t1\t6999",
            2,
        ),
        (
            "USN_CAP_490_5M_2026_DEC_LOSS",
            "BIZ_V2\t2026\t6\t5\tEXC\t4000000000\tUNIFORM:49050000000:30000000000:0:0\t0\t0\t0\t1\t0\t0",
            "BIZ_V2\t2026\t6\t5\tEXC\t4000000000\tUNIFORM:49050000100:30000000000:0:0\t0\t0\t0\t1\t0\t0",
            2,
        ),
    ]
    cmds = []
    for _, c1, c2, _ in checks:
        cmds.extend([c1, c2])
    outs = run_rf_cli(cmds)
    report = []
    for idx, (name, _, _, kind) in enumerate(checks):
        r1 = outs[2 * idx].split("\t")
        r2 = outs[2 * idx + 1].split("\t")
        if kind == 1:
            tax1, net1 = int(r1[5]), int(r1[6])
            tax2, net2 = int(r2[5]), int(r2[6])
            report.append(
                {
                    "cliff": name,
                    "tax_before_rub": tax1,
                    "tax_after_rub": tax2,
                    "tax_jump_rub": tax2 - tax1,
                    "net_drop_kop": net1 - net2,
                    "cliff_verified": net2 < net1,
                }
            )
        else:
            bur1, net1, loss1 = int(r1[13]), int(r1[14]), int(r1[2])
            bur2, net2, loss2 = int(r2[13]), int(r2[14]), int(r2[2])
            report.append(
                {
                    "cliff": name,
                    "burden_before_rub": bur1,
                    "burden_after_rub": bur2,
                    "burden_jump_rub": bur2 - bur1,
                    "net_drop_kop": net1 - net2,
                    "usn_loss_month_after": loss2,
                    "cliff_verified": bur2 > bur1 and net2 < net1,
                }
            )
    return report


def main():
    if not CLI_EXE.exists():
        print(f"ERROR: {CLI_EXE} not found", file=sys.stderr)
        sys.exit(1)

    nkrf_res = analyze_corpus(CORPORA_DIR / "nkrf_usn_nds_draft.rflaw", ["2026-02-15", "2026-01-15", "2026-03-10"])
    gk_res = analyze_corpus(CORPORA_DIR / "gk_sk_koap_mixed.rflaw", ["2025-06-01"])
    gaps = check_usn_nds_coverage_gaps(CORPORA_DIR / "nkrf_usn_nds_draft.rflaw")
    cliffs = scan_tax_cliffs_v2()

    full = {
        "nkrf_corpus_audit": nkrf_res,
        "gk_sk_koap_audit": gk_res,
        "usn_nds_coverage_gaps_z3": gaps,
        "verified_tax_cliffs_v2": cliffs,
    }
    out_file = RES_DIR / "v2_consistency_report.json"
    out_file.write_text(json.dumps(full, ensure_ascii=False, indent=2), encoding="utf-8")

    # Sanity assertions
    assert len(nkrf_res["certified_conflicts"]) == 3, f"Expected 3 conflicts (2 rate + 1 deontic) in nkrf draft, got {nkrf_res['certified_conflicts']}"
    assert any(c["kind"] == "DEONTIC_DEADLOCK" for c in nkrf_res["certified_conflicts"])
    assert "Проект-Мертвая-Норма" in nkrf_res["dead_unsat_norms"], "Dead norm not detected by Z3!"
    assert nkrf_res["date_audits"]["2026-01-15"]["broken_blankets_count"] == 1, "Expected broken blanket on 2026-01-15"
    assert nkrf_res["date_audits"]["2026-03-10"]["broken_blankets_count"] == 0, "Expected blanket resolved on 2026-03-10"
    assert nkrf_res["date_audits"]["2026-02-15"]["calc_no_term_false_positives"] == 0
    assert any(c["norm1"] == "ГК-ст168-п1-оспоримость" and c["norm2"] == "Проект-Сделка-Конфликт" for c in gk_res["certified_conflicts"])
    assert any(r["norm1"] == "ЗаконСубъекта-ст73" and r["norm2"] == "ФЗ-Вторжение-ст73" for r in gk_res["resolved_conflicts_by_hierarchy"])
    assert not gaps["with_reduced_vat_choice_5_7"]["gap_found"]
    assert gaps["with_standard_vat_choice_22"]["gap_found"]
    assert all(c["cliff_verified"] for c in cliffs)

    print(
        f"CONSISTENCY SOLVER OK: nkrf_conflicts={len(nkrf_res['certified_conflicts'])}, "
        f"dead={nkrf_res['dead_unsat_norms']}, gk_conflicts={len(gk_res['certified_conflicts'])}, "
        f"resolved_by_hierarchy={len(gk_res['resolved_conflicts_by_hierarchy'])}, "
        f"gap_22pct={gaps['with_standard_vat_choice_22']['witness_income_kop']} kop, "
        f"cliffs={len(cliffs)}/{len(cliffs)}"
    )


if __name__ == "__main__":
    main()
