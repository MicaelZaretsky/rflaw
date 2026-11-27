import json
import pathlib
import re
import urllib.parse

BASE = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = BASE / "lean_rf" / "RFLaw"
RES_DIR = BASE / "tools_and_data" / "results"


def audit_reports():
    print("=== REPORTS VOLUME & LINK AUDIT ===")
    files = sorted(BASE.glob("*.md"))
    md_link_re = re.compile(r"\[[^\]]+\]\(([^)#\s]+)(?:#[^)\s]*)?\)")
    total_chars = 0
    total_words = 0
    broken_links = []
    external_links = []
    placeholders = []
    base_resolved = BASE.resolve()
    for fp in files:
        txt = fp.read_text(encoding="utf-8")
        chars = len(txt)
        words = len(txt.split())
        pages_sm = chars / 4200.0
        total_chars += chars
        total_words += words
        if "БУДЕТ ЗАПОЛНЕНО" in txt:
            placeholders.append(fp.name)
        for m in md_link_re.finditer(txt):
            raw_link = urllib.parse.unquote(m.group(1).strip())
            if raw_link.startswith(("http://", "https://", "mailto:", "#")):
                continue
            if raw_link.startswith("file:///"):
                external_links.append((fp.name, raw_link))
                continue
            target = (fp.parent / raw_link).resolve()
            try:
                inside_base = target.is_relative_to(base_resolved)
            except Exception:
                inside_base = False
            if not inside_base:
                external_links.append((fp.name, raw_link))
            if not target.exists():
                broken_links.append((fp.name, raw_link))
        print(f"  {fp.name:62s} | {chars:6d} chars | {words:5d} words | ~{pages_sm:4.1f} p.")

    stale_marker = "bb63" + "64aa"
    user_tok = "Mi" + "khail"
    file_scheme = "file:" + "///C:/Users/"
    personal_pat = re.compile(rf"{file_scheme}|C:[\\/]Users[\\/]{user_tok}|\b{user_tok}\b")
    stale_hits = []
    personal_leaks = []
    for ext in ("*.py", "*.lean", "*.md", "*.js", "*.html", "*.css"):
        for fp in BASE.rglob(ext):
            if ".lake" in fp.parts or "results" in fp.parts:
                continue
            txt = fp.read_text(encoding="utf-8", errors="ignore")
            if stale_marker in txt:
                stale_hits.append(str(fp.relative_to(BASE)))
            if personal_pat.search(txt):
                personal_leaks.append(str(fp.relative_to(BASE)))

    print(
        f"TOTAL MD: {total_chars} chars, {total_words} words, "
        f"broken_links={len(broken_links)}, external_links={len(external_links)}, "
        f"personal_path_leaks={len(personal_leaks)}, stale_marker_hits={len(stale_hits)}, placeholders={placeholders}"
    )
    for fn, tgt in broken_links:
        print(f"  BROKEN: {fn} -> {tgt}")
    for fn, tgt in external_links:
        print(f"  EXTERNAL: {fn} -> {tgt}")
    for rel in personal_leaks:
        print(f"  PERSONAL_PATH_LEAK: {rel}")
    for rel in stale_hits:
        print(f"  STALE_REF: {rel}")
    return (
        len(broken_links) == 0
        and len(external_links) == 0
        and len(personal_leaks) == 0
        and len(stale_hits) == 0
        and len(placeholders) == 0
    )


def audit_lean_sources():
    print("\n=== LEAN SOURCE SANITY CHECK ===")
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    bad = []
    for fp in lean_files:
        txt = fp.read_text(encoding="utf-8")
        lines = []
        in_block = False
        for ln in txt.splitlines():
            s = ln.strip()
            if s.startswith("/-"):
                in_block = True
            if in_block:
                if "-/" in s:
                    in_block = False
                continue
            if "--" in s:
                s = s.split("--", 1)[0]
            if re.search(r"\b(?:sorry|native_decide)\b", s) or re.match(r"^(?:private\s+)?axiom\b", s):
                bad.append((str(fp.relative_to(LEAN_DIR)), ln.strip()))
        print(f"  {str(fp.relative_to(LEAN_DIR)):35s} | {len(txt.splitlines()):4d} lines")
    print(f"Suspicious sorry/axiom/native_decide hits: {len(bad)}")
    for fn, ln in bad:
        print(f"  HIT: {fn}: {ln}")
    return len(bad) == 0


def audit_v2_artifacts():
    print("\n=== RFLaw V2 ARTIFACTS AUDIT ===")
    ok = True

    build_log = RES_DIR / "lake_v2_build.log"
    if not build_log.exists() or build_log.stat().st_size == 0:
        print("  FAIL: lake_v2_build.log missing or empty")
        ok = False
    else:
        btxt = build_log.read_text(encoding="utf-8", errors="ignore")
        if "Build completed successfully" not in btxt:
            print("  FAIL: lake_v2_build.log does not contain 'Build completed successfully'")
            ok = False
        else:
            print("  OK: lake_v2_build.log")

    ax_log = RES_DIR / "axioms_v2_audit.log"
    if not ax_log.exists():
        print("  FAIL: axioms_v2_audit.log missing")
        ok = False
    else:
        atxt = ax_log.read_text(encoding="utf-8")
        thm_lines = [
            ln for ln in atxt.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        if len(thm_lines) != 54 or "sorryAx" in atxt or "Lean.ofReduceBool" in atxt:
            print(
                f"  FAIL: axioms_v2_audit.log count={len(thm_lines)}, "
                f"sorryAx={'sorryAx' in atxt}, ofReduceBool={'Lean.ofReduceBool' in atxt}"
            )
            ok = False
        else:
            print(f"  OK: axioms_v2_audit.log ({len(thm_lines)} theorems, 0 sorryAx, 0 ofReduceBool)")

    fns_file = RES_DIR / "v2_golden_fns.json"
    if not fns_file.exists():
        print("  FAIL: v2_golden_fns.json missing")
        ok = False
    else:
        fns = json.loads(fns_file.read_text(encoding="utf-8"))
        if not (fns.get("all_passed") is True and fns.get("passed") == 11 and fns.get("total_cases") == 11):
            print(f"  FAIL: v2_golden_fns.json -> {fns.get('passed')}/{fns.get('total_cases')}")
            ok = False
        else:
            print("  OK: v2_golden_fns.json (11/11 passed)")

    cons_file = RES_DIR / "v2_consistency_report.json"
    if not cons_file.exists():
        print("  FAIL: v2_consistency_report.json missing")
        ok = False
    else:
        cons = json.loads(cons_file.read_text(encoding="utf-8"))
        nkrf_c = len(cons["nkrf_corpus_audit"]["certified_conflicts"])
        gk_c = len(cons["gk_sk_koap_audit"]["certified_conflicts"])
        gk_r = len(cons["gk_sk_koap_audit"]["resolved_conflicts_by_hierarchy"])
        cliffs_ok = all(c["cliff_verified"] for c in cons["verified_tax_cliffs_v2"])
        if not (nkrf_c == 3 and gk_c == 1 and gk_r == 1 and cliffs_ok):
            print(f"  FAIL: v2_consistency_report.json (nkrf={nkrf_c}, gk={gk_c}, res={gk_r}, cliffs={cliffs_ok})")
            ok = False
        else:
            print("  OK: v2_consistency_report.json (nkrf=3, gk=1, resolved=1, cliffs=4/4)")

    mut_file = RES_DIR / "v2_mutation_report.json"
    if not mut_file.exists():
        print("  FAIL: v2_mutation_report.json missing")
        ok = False
    else:
        mut = json.loads(mut_file.read_text(encoding="utf-8"))
        if not (
            mut.get("mutation_score_pct") == 100.0
            and mut.get("killed_count") == 10
            and mut.get("total_mutations") == 10
            and mut.get("all_source_hashes_restored") is True
        ):
            print(f"  FAIL: v2_mutation_report.json -> {mut.get('killed_count')}/{mut.get('total_mutations')}")
            ok = False
        else:
            print("  OK: v2_mutation_report.json (10/10 killed = 100.0%, hashes restored)")

    if ok:
        print("ALL V2 ARTIFACTS OK")
    return ok


def audit_v3_artifacts():
    print("\n=== RFLaw V3 ARTIFACTS AUDIT ===")
    ok = True

    build_log = RES_DIR / "lake_v3_build.log"
    if not build_log.exists() or build_log.stat().st_size == 0:
        print("  FAIL: lake_v3_build.log missing or empty")
        ok = False
    else:
        btxt = build_log.read_text(encoding="utf-8", errors="ignore")
        if "Build completed successfully" not in btxt:
            print("  FAIL: lake_v3_build.log missing 'Build completed successfully'")
            ok = False
        else:
            print("  OK: lake_v3_build.log")

    ax_log = RES_DIR / "axioms_v3_audit.log"
    if not ax_log.exists():
        print("  FAIL: axioms_v3_audit.log missing")
        ok = False
    else:
        atxt = ax_log.read_text(encoding="utf-8")
        thm_lines = [
            ln for ln in atxt.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        if len(thm_lines) != 72 or "sorryAx" in atxt or "Lean.ofReduceBool" in atxt:
            print(
                f"  FAIL: axioms_v3_audit.log count={len(thm_lines)}, "
                f"sorryAx={'sorryAx' in atxt}, ofReduceBool={'Lean.ofReduceBool' in atxt}"
            )
            ok = False
        else:
            print(f"  OK: axioms_v3_audit.log ({len(thm_lines)} theorems, 0 sorryAx, 0 ofReduceBool)")

    pr_file = RES_DIR / "v3_legislative_pr_report.json"
    html_file = RES_DIR / "legislative_pr_report.html"
    if not pr_file.exists() or not html_file.exists() or html_file.stat().st_size == 0:
        print("  FAIL: v3_legislative_pr_report.json or legislative_pr_report.html missing")
        ok = False
    else:
        pr = json.loads(pr_file.read_text(encoding="utf-8"))
        spec_ok = pr["nkrf_repaired_spec"]["verdict"] == "KERNEL_CERTIFIED" and len(pr["nkrf_repaired_spec"]["z3_cross_check"]["certified_conflicts"]) == 0
        carve_ok = pr["nkrf_repaired_carveout"]["verdict"] == "KERNEL_CERTIFIED" and len(pr["nkrf_repaired_carveout"]["z3_cross_check"]["certified_conflicts"]) == 0
        gk_ok = pr["gk_repaired_spec"]["verdict"] == "KERNEL_CERTIFIED" and len(pr["gk_repaired_spec"]["z3_cross_check"]["open_texture_hart_norms"]) == 5
        bt_ok = len(pr["bitemporal_suite"]) == 7 and all(b["passed"] for b in pr["bitemporal_suite"])
        if not (pr["nkrf_base"]["consistent"] and spec_ok and carve_ok and gk_ok and bt_ok):
            print(f"  FAIL: v3_legislative_pr_report.json checks failed")
            ok = False
        else:
            print("  OK: v3_legislative_pr_report.json & legislative_pr_report.html (SPEC+CARVEOUT+GK+7/7 bitemporal)")

    mut3_file = RES_DIR / "v3_mutation_report.json"
    if not mut3_file.exists():
        print("  FAIL: v3_mutation_report.json missing")
        ok = False
    else:
        m3 = json.loads(mut3_file.read_text(encoding="utf-8"))
        if not (
            m3.get("mutation_score_pct") == 100.0
            and m3.get("killed_count") == 13
            and m3.get("total_mutations") == 13
            and m3.get("all_source_hashes_restored") is True
        ):
            print(f"  FAIL: v3_mutation_report.json -> {m3.get('killed_count')}/{m3.get('total_mutations')}")
            ok = False
        else:
            print("  OK: v3_mutation_report.json (13/13 killed = 100.0%, hashes restored)")

    if ok:
        print("ALL V2 & V3 ARTIFACTS OK")
    return ok


def audit_v4_artifacts() -> bool:
    print("Auditing v4 breakthrough artifacts...")
    ok = True

    build_log = RES_DIR / "lake_v4_build.log"
    if not build_log.exists() or build_log.stat().st_size == 0:
        print("  FAIL: lake_v4_build.log missing or empty")
        ok = False
    else:
        btxt = build_log.read_text(encoding="utf-8", errors="ignore")
        if "Build completed successfully" not in btxt:
            print("  FAIL: lake_v4_build.log missing 'Build completed successfully'")
            ok = False
        else:
            print("  OK: lake_v4_build.log")

    ax_log = RES_DIR / "axioms_v4_audit.log"
    if not ax_log.exists():
        print("  FAIL: axioms_v4_audit.log missing")
        ok = False
    else:
        atxt = ax_log.read_text(encoding="utf-8")
        thm_lines = [
            ln for ln in atxt.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        if len(thm_lines) != 85 or "sorryAx" in atxt or "Lean.ofReduceBool" in atxt:
            print(
                f"  FAIL: axioms_v4_audit.log count={len(thm_lines)}, "
                f"sorryAx={'sorryAx' in atxt}, ofReduceBool={'Lean.ofReduceBool' in atxt}"
            )
            ok = False
        else:
            print(f"  OK: axioms_v4_audit.log ({len(thm_lines)} theorems, 0 sorryAx, 0 ofReduceBool)")

    rep_file = RES_DIR / "v4_breakthrough_report.json"
    html_file = RES_DIR / "rflaw_observatory.html"
    if not rep_file.exists() or not html_file.exists() or html_file.stat().st_size == 0:
        print("  FAIL: v4_breakthrough_report.json or rflaw_observatory.html missing")
        ok = False
    else:
        rep = json.loads(rep_file.read_text(encoding="utf-8"))
        arb = rep.get("arbitrage", {})
        pcc = rep.get("proof_carrying", {})
        htxt = html_file.read_text(encoding="utf-8")
        zero_cdn = ("http://" not in htxt) and ("https://" not in htxt)
        arb_ok = (
            len(arb.get("cliff_net_monotone_violations", [])) >= 2
            and len(arb.get("seamless_net_monotone_violations", [])) == 0
        )
        pcc_ok = (
            pcc.get("certified_count") == 3
            and pcc.get("hart_escalation_count") == 1
            and pcc.get("total_tamper_attacks") == 6
            and pcc.get("rejected_tamper_attacks") == 6
        )
        if not (zero_cdn and arb_ok and pcc_ok):
            print(f"  FAIL: v4 report/html check failed (zero_cdn={zero_cdn}, arb_ok={arb_ok}, pcc_ok={pcc_ok})")
            ok = False
        else:
            print("  OK: v4_breakthrough_report.json & rflaw_observatory.html (zero-CDN, cliff vs seamless, 3+1 PCC, 6/6 tampers)")

    mut4_file = RES_DIR / "v4_mutation_report.json"
    if not mut4_file.exists():
        print("  FAIL: v4_mutation_report.json missing")
        ok = False
    else:
        m4 = json.loads(mut4_file.read_text(encoding="utf-8"))
        if not (
            m4.get("mutation_score_pct") == 100.0
            and m4.get("killed_count") == 15
            and m4.get("total_mutations") == 15
            and m4.get("all_source_hashes_restored") is True
        ):
            print(f"  FAIL: v4_mutation_report.json -> {m4.get('killed_count')}/{m4.get('total_mutations')}")
            ok = False
        else:
            print("  OK: v4_mutation_report.json (15/15 killed = 100.0%, hashes restored)")

    if ok:
        print("ALL V2, V3 & V4 ARTIFACTS OK")
    return ok


def audit_v5_artifacts() -> bool:
    print("Auditing v5 Citizen Shield MVP artifacts...")
    ok = True

    build_log = RES_DIR / "lake_v5_build.log"
    if not build_log.exists() or build_log.stat().st_size == 0:
        print("  FAIL: lake_v5_build.log missing or empty")
        ok = False
    else:
        btxt = build_log.read_text(encoding="utf-8", errors="ignore")
        if "Build completed successfully" not in btxt:
            print("  FAIL: lake_v5_build.log missing 'Build completed successfully'")
            ok = False
        else:
            print("  OK: lake_v5_build.log")

    ax_log = RES_DIR / "axioms_v5_audit.log"
    if not ax_log.exists():
        print("  FAIL: axioms_v5_audit.log missing")
        ok = False
    else:
        atxt = ax_log.read_text(encoding="utf-8")
        thm_lines = [
            ln for ln in atxt.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        if len(thm_lines) != 91 or "sorryAx" in atxt or "Lean.ofReduceBool" in atxt:
            print(
                f"  FAIL: axioms_v5_audit.log count={len(thm_lines)}, "
                f"sorryAx={'sorryAx' in atxt}, ofReduceBool={'Lean.ofReduceBool' in atxt}"
            )
            ok = False
        else:
            print(f"  OK: axioms_v5_audit.log ({len(thm_lines)} theorems, 0 sorryAx, 0 ofReduceBool)")

    rep_file = RES_DIR / "v5_citizen_shield_report.json"
    html_file = RES_DIR / "citizen_shield_demo.html"
    if not rep_file.exists() or not html_file.exists() or html_file.stat().st_size == 0:
        print("  FAIL: v5_citizen_shield_report.json or citizen_shield_demo.html missing")
        ok = False
    else:
        rep = json.loads(rep_file.read_text(encoding="utf-8"))
        htxt = html_file.read_text(encoding="utf-8")
        zero_cdn = ("http://" not in htxt) and ("https://" not in htxt)
        soc_ok = rep.get("social", {}).get("plus_1k_current_delta_rub", 0) < 0 and rep.get("social", {}).get("plus_1k_seamless_delta_rub", 0) > 0
        dep_ok = rep.get("social_deposit_trap", {}).get("current", {}).get("denial_code") == "DEPOSIT_ABOVE_PM"
        sh_ok = rep.get("shield", {}).get("certificate", {}).get("status") == "CERT_VERIFIED"
        if not (zero_cdn and soc_ok and dep_ok and sh_ok):
            print(f"  FAIL: v5 report/demo check failed (zero_cdn={zero_cdn}, soc_ok={soc_ok}, dep_ok={dep_ok}, sh_ok={sh_ok})")
            ok = False
        else:
            print("  OK: v5_citizen_shield_report.json & citizen_shield_demo.html (zero-CDN, poverty trap, deposit cliff, PCC)")

    mut5_file = RES_DIR / "v5_mutation_report.json"
    if not mut5_file.exists():
        print("  FAIL: v5_mutation_report.json missing")
        ok = False
    else:
        m5 = json.loads(mut5_file.read_text(encoding="utf-8"))
        if not (
            m5.get("mutation_score_pct") == 100.0
            and m5.get("killed_count") == 17
            and m5.get("total_mutations") == 17
            and m5.get("all_source_hashes_restored") is True
        ):
            print(f"  FAIL: v5_mutation_report.json -> {m5.get('killed_count')}/{m5.get('total_mutations')}")
            ok = False
        else:
            print("  OK: v5_mutation_report.json (17/17 killed = 100.0%, hashes restored)")

    if ok:
        print("ALL V2, V3, V4 & V5 ARTIFACTS OK")
    return ok


def audit_v09_release() -> bool:
    print("Auditing v0.9 GitHub release files...")
    required = [
        "LICENSE",
        ".gitignore",
        "requirements.txt",
        "CONTRIBUTING.md",
        "CHANGELOG.md",
        ".github/workflows/ci.yml",
        "examples/api_quickstart.py",
        "examples/custom_bill_sample.rflaw",
    ]
    missing = [rel for rel in required if not (BASE / rel).exists()]
    if missing:
        print(f"  FAIL: missing v0.9 release files: {missing}")
        return False
    print(f"  OK: all {len(required)} GitHub v0.9 release files present")
    print("ALL V2, V3, V4, V5 & V0.9 OK")
    return True


def audit_v10_artifacts() -> bool:
    print("Auditing v1.0.0 breakthrough artifacts...")
    ok = True

    build_log = RES_DIR / "lake_v10_build.log"
    if not build_log.exists() or build_log.stat().st_size == 0:
        print("  FAIL: lake_v10_build.log missing or empty")
        ok = False
    else:
        btxt = build_log.read_text(encoding="utf-8", errors="ignore")
        if "Build completed successfully" not in btxt:
            print("  FAIL: lake_v10_build.log missing 'Build completed successfully'")
            ok = False
        else:
            print("  OK: lake_v10_build.log")

    ax_log = RES_DIR / "axioms_v10_audit.log"
    if not ax_log.exists():
        print("  FAIL: axioms_v10_audit.log missing")
        ok = False
    else:
        atxt = ax_log.read_text(encoding="utf-8")
        thm_lines = [
            ln for ln in atxt.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        if len(thm_lines) != 105 or "sorryAx" in atxt or "Lean.ofReduceBool" in atxt:
            print(
                f"  FAIL: axioms_v10_audit.log count={len(thm_lines)}, "
                f"sorryAx={'sorryAx' in atxt}, ofReduceBool={'Lean.ofReduceBool' in atxt}"
            )
            ok = False
        else:
            print(f"  OK: axioms_v10_audit.log ({len(thm_lines)} theorems, 0 sorryAx, 0 ofReduceBool)")

    mut10_file = RES_DIR / "v10_mutation_report.json"
    if not mut10_file.exists():
        print("  FAIL: v10_mutation_report.json missing")
        ok = False
    else:
        m10 = json.loads(mut10_file.read_text(encoding="utf-8"))
        if not (
            m10.get("mutation_score_pct") == 100.0
            and m10.get("killed_count") == 21
            and m10.get("total_mutations") == 21
            and m10.get("all_source_hashes_restored") is True
        ):
            print(f"  FAIL: v10_mutation_report.json -> {m10.get('killed_count')}/{m10.get('total_mutations')}")
            ok = False
        else:
            print("  OK: v10_mutation_report.json (21/21 killed = 100.0%, hashes restored)")

    reg89_file = RES_DIR / "v10_89_regions_report.json"
    if not reg89_file.exists():
        print("  FAIL: v10_89_regions_report.json missing")
        ok = False
    else:
        r89 = json.loads(reg89_file.read_text(encoding="utf-8"))
        if not (
            r89.get("regions_count") == 89
            and r89.get("all_have_poverty_trap") is True
            and r89.get("all_joint_reform_monotone") is True
        ):
            print(f"  FAIL: v10_89_regions_report.json summary mismatch: {list(r89.keys())}")
            ok = False
        else:
            print("  OK: v10_89_regions_report.json (89/89 federal subjects, all monotone)")

    docs_index = BASE / "docs" / "index.html"
    pages_yml = BASE / ".github" / "workflows" / "pages.yml"
    if not docs_index.exists() or docs_index.stat().st_size == 0 or not pages_yml.exists():
        print("  FAIL: docs/index.html or .github/workflows/pages.yml missing")
        ok = False
    else:
        dtxt = docs_index.read_text(encoding="utf-8")
        zero_cdn = ("http://" not in dtxt) and ("https://" not in dtxt)
        if not zero_cdn:
            print("  FAIL: docs/index.html contains external http/https link")
            ok = False
        else:
            print("  OK: docs/index.html (zero-CDN interactive GitHub Pages) & pages.yml")

    if ok:
        print("ALL V1.0.0 ARTIFACTS OK")
    return ok


def audit_v20_artifacts() -> bool:
    print("Auditing v2.0.1 breakthrough & audit-hardened artifacts...")
    ok = True

    build_log = RES_DIR / "lake_v20_build.log"
    if not build_log.exists() or "Build completed successfully" not in build_log.read_text(encoding="utf-8", errors="ignore"):
        print("  FAIL: lake_v20_build.log missing or incomplete")
        ok = False
    else:
        print("  OK: lake_v20_build.log")

    ax_log = RES_DIR / "axioms_v20_audit.log"
    if not ax_log.exists():
        print("  FAIL: axioms_v20_audit.log missing")
        ok = False
    else:
        atxt = ax_log.read_text(encoding="utf-8")
        thm_lines = [
            ln for ln in atxt.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        if len(thm_lines) != 132 or "sorryAx" in atxt or "Lean.ofReduceBool" in atxt:
            print(f"  FAIL: axioms_v20_audit.log count={len(thm_lines)}, sorry={'sorryAx' in atxt}, rb={'Lean.ofReduceBool' in atxt}")
            ok = False
        else:
            print("  OK: axioms_v20_audit.log (132 theorems, 0 sorryAx, 0 ofReduceBool)")

    exp2_file = RES_DIR / "exp2_diff_results.json"
    if not exp2_file.exists():
        print("  FAIL: exp2_diff_results.json missing")
        ok = False
    else:
        e2 = json.loads(exp2_file.read_text(encoding="utf-8"))
        if not (e2.get("total_profiles") == 52000 and e2.get("unknown_cmd_count") == 0 and e2.get("mismatch_count") == 0):
            print(f"  FAIL: exp2_diff_results.json -> total={e2.get('total_profiles')}, unk={e2.get('unknown_cmd_count')}, mis={e2.get('mismatch_count')}")
            ok = False
        else:
            print(f"  OK: exp2_diff_results.json (52000/52000 profiles, 0 unknown, 0 mismatches, ndfl_carry={e2.get('ndfl_zero_month_carry_cases', 0)})")

    mut20_file = RES_DIR / "v20_mutation_report.json"
    if not mut20_file.exists():
        print("  FAIL: v20_mutation_report.json missing")
        ok = False
    else:
        m20 = json.loads(mut20_file.read_text(encoding="utf-8"))
        if not (
            m20.get("mutation_score_pct") == 100.0
            and m20.get("killed_count") == 27
            and m20.get("total_mutations") == 27
            and m20.get("all_source_hashes_restored") is True
        ):
            print(f"  FAIL: v20_mutation_report.json -> {m20.get('killed_count')}/{m20.get('total_mutations')}")
            ok = False
        else:
            print("  OK: v20_mutation_report.json (27/27 killed = 100.0%, hashes restored)")

    pp761_file = RES_DIR / "v11_pp761_89_report.json"
    sozd_file = RES_DIR / "v12_sozd_benchmark.json"
    paper_tbl = RES_DIR / "v20_paper_tables.json"
    tex_file = BASE / "paper" / "rflaw_v2_arxiv.tex"
    bib_file = BASE / "paper" / "references.bib"
    for p in (pp761_file, sozd_file, paper_tbl, tex_file, bib_file):
        if not p.exists() or p.stat().st_size == 0:
            print(f"  FAIL: missing/empty {p}")
            ok = False
    if pp761_file.exists():
        r761 = json.loads(pp761_file.read_text(encoding="utf-8"))
        if r761.get("regions_count") != 89 or r761.get("naive_50_reform_broken_regions") != 84 or r761.get("sharp_bound_monotone_regions") != 89:
            print(f"  FAIL: v11_pp761_89_report.json mismatch: {r761.get('naive_50_reform_broken_regions')}/{r761.get('regions_count')}")
            ok = False
        else:
            print("  OK: v11_pp761_89_report.json (89 regions, 84/89 broken 50% taper -> 89/89 sharp monotone)")
    if sozd_file.exists():
        rs = json.loads(sozd_file.read_text(encoding="utf-8"))
        cg = rs.get("cross_graph", {})
        if rs.get("corpora_count") != 16 or rs.get("total_norms") != 40 or cg.get("cascade_affected_count") != 5:
            print(f"  FAIL: v12_sozd_benchmark.json mismatch")
            ok = False
        else:
            print("  OK: v12_sozd_benchmark.json (16 corpora, 40 norms, CrossGraph cascade 3 -> 5)")

    essays = [
        "17_Эссе_1_Точная_Модель_ПП761_Квадратичный_Коэффициент_K_и_Имущественный_Ценз.md",
        "18_Эссе_2_Реальные_Законопроекты_СОЗД_Омнибусы_и_Перекрестные_Бланкеты.md",
        "19_Эссе_3_Вечный_Битемпоральный_Семантический_Дифф_Квантификация_По_Времени.md",
        "20_Эссе_4_Научная_Парадигма_Доказательного_Права_Критика_Рецензента_2_и_Будущее_RFLaw.md",
    ]
    for ef in essays:
        ep = BASE / ef
        if not ep.exists():
            print(f"  FAIL: missing essay {ef}")
            ok = False
        else:
            ln = len(ep.read_text(encoding="utf-8"))
            if ln < 42000:
                print(f"  FAIL: {ef} too short ({ln} < 42000 chars)")
                ok = False
            else:
                print(f"  OK: {ef} ({ln} chars, {ln / 4200.0:.2f} small-print pages)")

    if ok:
        print("ALL V2.0.0 ARTIFACTS OK")
    return ok


if __name__ == "__main__":
    ok1 = audit_reports()
    ok2 = audit_lean_sources()
    ok3 = audit_v2_artifacts()
    ok4 = audit_v3_artifacts()
    ok5 = audit_v4_artifacts()
    ok6 = audit_v5_artifacts()
    ok7 = audit_v09_release()
    ok8 = audit_v10_artifacts()
    ok9 = audit_v20_artifacts()
    if not (ok1 and ok2 and ok3 and ok4 and ok5 and ok6 and ok7 and ok8 and ok9):
        raise SystemExit(1)
