import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time

BASE_DIR = pathlib.Path(__file__).resolve().parent
ROOT_DIR = BASE_DIR.parent
LEAN_DIR = ROOT_DIR / "lean_rf"
RES_DIR = BASE_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)


def make_lean_env():
    env = os.environ.copy()
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    return env


def get_lake_exe(env) -> str:
    found = shutil.which("lake", path=env["PATH"])
    if found:
        return found
    lake_bin = "lake.exe" if os.name == "nt" else "lake"
    candidate = pathlib.Path.home() / ".elan" / "bin" / lake_bin
    return str(candidate)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


MUTATIONS = [
    {
        "id": "M01_Temporal_st5_bug_reintroduced",
        "file": "RFLaw/Core/Temporal.lean",
        "target": "| .taxWorseningArt5 p => periodStartOnOrAfter p (nextDay (addOneMonth pub))",
        "replacement": "| .taxWorseningArt5 p => maxDate (addOneMonth pub) (periodStartOnOrAfter p pub)",
        "desc": "Возврат бага v1 п. 1 ст. 5 НК РФ (опубликованный 05.12 вступает 05.01)",
    },
    {
        "id": "M02_Temporal_foiv_no_minyust",
        "file": "RFLaw/Core/Temporal.lean",
        "target": "if a.kind == .foivOrder && a.minyustRegNo.isNone then none",
        "replacement": "if false then none",
        "desc": "Допуск ведомственных актов ФОИВ без госрегистрации Минюста (ПП № 1009)",
    },
    {
        "id": "M03_Hierarchy_subject_above_president",
        "file": "RFLaw/Core/Hierarchy.lean",
        "target": "| .subjectLaw          => if n.scope == .exclusiveSubjectArt73 then 65 else 35",
        "replacement": "| .subjectLaw          => if n.scope == .exclusiveSubjectArt73 then 65 else 55",
        "desc": "Возврат конституционного бага v1: закон субъекта вне ст. 73 выше Указа Президента",
    },
    {
        "id": "M04_Hierarchy_lex_specialis_asymm",
        "file": "RFLaw/Core/Hierarchy.lean",
        "target": "if aSpec && bSpec then",
        "replacement": "if false then",
        "desc": "Потеря симметрии при цикле lex specialis (результат зависит от порядка аргументов)",
    },
    {
        "id": "M05_USN_disable_usn6_deduction",
        "file": "RFLaw/NKRF/USN_NDS.lean",
        "target": "if hasEmployees then\n    rawTaxRub - min insRub (rawTaxRub / 2)\n  else\n    rawTaxRub - min insRub rawTaxRub",
        "replacement": "if hasEmployees then rawTaxRub else rawTaxRub",
        "desc": "Отключение уменьшения УСН-6 на страховые взносы (п. 3.1 ст. 346.21 НК РФ)",
    },
    {
        "id": "M06_USN_vat_included_not_deducted",
        "file": "RFLaw/NKRF/USN_NDS.lean",
        "target": "let vat := calcVatIncludedKop grossKop vatBps\n        (grossKop - vat, vat)",
        "replacement": "let vat := calcVatIncludedKop grossKop vatBps\n        (grossKop, vat)",
        "desc": "Неисключение расчётного НДС из базы УСН при цене с НДС (Письмо ФНС СД-4-3/11836@)",
    },
    {
        "id": "M07_USN_msp_ignore_epvb_cap",
        "file": "RFLaw/NKRF/USN_NDS.lean",
        "target": "def mspMonthMil (wage cumBefore epvb mrot15 : Kopecks) : Nat :=\n  let remEpvb := epvb - min cumBefore epvb\n  let inEpvb := min wage remEpvb",
        "replacement": "def mspMonthMil (wage cumBefore epvb mrot15 : Kopecks) : Nat :=\n  let remEpvb := epvb - min cumBefore epvb\n  let inEpvb := wage",
        "desc": "Игнорирование потолка ЕПВБ для льготы МСП (30% сверх ЕПВБ до 1.5 МРОТ)",
    },
    {
        "id": "M08_USN_no_monthly_vat_next_month",
        "file": "RFLaw/NKRF/USN_NDS.lean",
        "target": "let nextVatActive := st.vatActive || (nextCum > cfg.vatExemptCapKop)",
        "replacement": "let nextVatActive := st.vatActive",
        "desc": "Отключение помесячного старта обязанности по НДС со следующего месяца (п. 5 ст. 145)",
    },
    {
        "id": "M09_Consistency_calc_no_term_pp96",
        "file": "RFLaw/NormLogic/Consistency.lean",
        "target": "let hasMissingTerm : Bool :=\n    n.normClass == .procedural &&",
        "replacement": "let hasMissingTerm : Bool :=\n    true &&",
        "desc": "Возврат бага v1: ложные срабатывания PP96_NO_TERM на расчётных нормах",
    },
    {
        "id": "M10_Consistency_unrelated_defeater_bug",
        "file": "RFLaw/NormLogic/Consistency.lean",
        "target": "(effectsConflict n.effect other.effect).isSome &&\n  (outcomeKind (resolveConflictOnDate d other.toConflictNorm n.toConflictNorm) == .kFirst)",
        "replacement": "true &&\n  (outcomeKind (resolveConflictOnDate d other.toConflictNorm n.toConflictNorm) == .kFirst)",
        "desc": "Подавление акта ФОИВ неконфликтующим ФЗ по другому предмету (ошибка фильтра победителей)",
    },
    {
        "id": "M11_Bitemporal_allow_retro_worsening",
        "file": "RFLaw/Core/Bitemporal.lean",
        "target": "(ba.actMeta.regime == .taxImprovingRetro) &&",
        "replacement": "true &&",
        "desc": "Допуск обратной силы для ухудшающего налогового закона в нарушение ст. 57 Конституции / п. 2 ст. 5 НК РФ",
    },
    {
        "id": "M12_CompleteProver_drop_snap_upper_cell",
        "file": "RFLaw/NormLogic/CompleteProver.lean",
        "target": "if prev + 1 < t then (prev + 1) :: t :: cellRepsAfter t ts",
        "replacement": "if false then (prev + 1) :: t :: cellRepsAfter t ts",
        "desc": "Пропуск промежуточной ячейки в клеточном разбиении порогов CompleteProver",
    },
    {
        "id": "M13_BillRepair_skip_clean_check",
        "file": "RFLaw/NormLogic/BillRepair.lean",
        "target": "if isCleanCorpus cur d then some (acc.reverse, cur) else none",
        "replacement": "some (acc.reverse, cur)",
        "desc": "Снятие финальной гарантии непротиворечивости в синтезаторе поправок BillRepair",
    },
    {
        "id": "M14_TaxTrilemma_break_seamless_monotonicity",
        "file": "RFLaw/Mechanism/TaxTrilemma.lean",
        "target": "def seamlessVatBrackets2026 : List (Nat × Nat) :=\n  [(2_000_000_000, 500), (27_250_000_000, 200)]",
        "replacement": "def seamlessVatBrackets2026 : List (Nat × Nat) :=\n  [(2_000_000_000, 12000), (27_250_000_000, 200)]",
        "desc": "Порча бесшовной маржинальной шкалы: маржинальная ставка > 100% ломает NetMonotone",
    },
    {
        "id": "M15_Certificate_bypass_defeater_check",
        "file": "RFLaw/ProofCarrying/Certificate.lean",
        "target": "checkAllExcsFalse env winner.exceptions cert.excRefutes &&\n      checkDefeaterRefutation cert.date env winner corpus cert.defeatRefutes",
        "replacement": "checkAllExcsFalse env winner.exceptions cert.excRefutes &&\n      true",
        "desc": "Отключение проверки опровержения контр-норм (defeaters) в доверенном чекере verifyCert",
    },
    {
        "id": "M16_Social_break_seamless_taper",
        "file": "RFLaw/Social/UniversalBenefit.lean",
        "target": "def defaultSeamlessTaperBps : Nat := 5000",
        "replacement": "def defaultSeamlessTaperBps : Nat := 12000",
        "desc": "Порча бесшовного сглаживания единого пособия: коэффициент снижения > 100% ломает монотонность семьи",
    },
    {
        "id": "M17_Social_ignore_deposit_cliff",
        "file": "RFLaw/Social/UniversalBenefit.lean",
        "target": "else if !p.depositClosed6MonthsAgo && p.annualDepositInterestKop > p.pmPerCapitaKop then",
        "replacement": "else if false then",
        "desc": "Игнорирование обрыва по процентам вклада (> 1 ПМ) в правилах единого пособия (ПП № 2330)",
    },
    {
        "id": "M18_Joint_break_compositional_sum",
        "file": "RFLaw/Mechanism/JointTaxBenefit.lean",
        "target": "[ { baseKop := baseSoc, thresholdKop := thSoc, taperBps := 4000 }",
        "replacement": "[ { baseKop := baseSoc, thresholdKop := thSoc, taperBps := 7500 }",
        "desc": "Нарушение композиционной суммы в единой реформе 2026 (13% + 75% + 22% = 110% > 100%)",
    },
    {
        "id": "M19_Joint_drop_housing_norm_cap",
        "file": "RFLaw/Mechanism/JointTaxBenefit.lean",
        "target": "jkuNormKop - ownShare",
        "replacement": "jkuNormKop + ownShare",
        "desc": "Выход жилищной субсидии ПП № 761 за пределы регионального стандарта стоимости ЖКХ",
    },
    {
        "id": "M20_Amendment_ignore_rate_hike",
        "file": "RFLaw/NormLogic/AmendmentImpact.lean",
        "target": "| .taxRate obj2 r2 => obj == obj2 && r1 < r2",
        "replacement": "| .taxRate obj2 _r2 => obj == obj2 && false",
        "desc": "Сокрытие повышения налоговой ставки в верификаторе не-ухудшения поправок (ст. 5 НК РФ)",
    },
    {
        "id": "M21_Amendment_skip_forward_equiv",
        "file": "RFLaw/NormLogic/AmendmentImpact.lean",
        "target": "wins1.all (fun n => effectPresent n.effect wins2) &&",
        "replacement": "true &&",
        "desc": "Пропуск проверки потери существующих норм при верификации эквивалентности редакций",
    },
    {
        "id": "M22_Housing761_drop_quadratic_K",
        "file": "RFLaw/Social/HousingSubsidy761.lean",
        "target": "  if incKop ≤ pmFamKop then\n    incKop * incKop * mddBps",
        "replacement": "  if incKop ≤ pmFamKop then\n    incKop * mddBps * pmFamKop",
        "desc": "Замена квадратичного коэффициента K=Y/ПМ в ПП № 761 на линейную формулу для малоимущих",
    },
    {
        "id": "M23_Housing761_ignore_court_debt",
        "file": "RFLaw/Social/HousingSubsidy761.lean",
        "target": "!prop.hasConfirmedCourtUtilityDebt3Y &&",
        "replacement": "true &&",
        "desc": "Игнорирование судебного долга за ЖКУ (ч. 5 ст. 159 ЖК РФ) при назначении субсидии",
    },
    {
        "id": "M24_CrossGraph_drop_cycle_check",
        "file": "RFLaw/Blanket/CrossGraph.lean",
        "target": "g.any (fun e => canReach g.length g e.targetNorm e.srcNorm)",
        "replacement": "let _ := g; false",
        "desc": "Отключение детектора циклических бланкетных ссылок («матрёшек»)",
    },
    {
        "id": "M25_CrossGraph_drop_transitive_cascade",
        "file": "RFLaw/Blanket/CrossGraph.lean",
        "target": "else (directAdj g u).any (fun w => canReach n g w v)",
        "replacement": "else let _ := g; false",
        "desc": "Обрыв транзитивного поиска в графе бланкетов (только прямые соседи теряются)",
    },
    {
        "id": "M26_TemporalDiff_ignore_repeal_date",
        "file": "RFLaw/NormLogic/TemporalAmendmentImpact.lean",
        "target": "    let repL := match n.actMeta.repealedDate with\n      | some rep => if d0.toYMD ≤ rep.toYMD then [rep] else []",
        "replacement": "    let repL := match n.actMeta.repealedDate with\n      | some _ => []",
        "desc": "Игнорирование сроков утраты силы (sunset clauses) при вечной проверке поправок ∀ d ≥ d₀",
    },
    {
        "id": "M27_TemporalDiff_ignore_effective_date",
        "file": "RFLaw/NormLogic/TemporalAmendmentImpact.lean",
        "target": "    let effL := match effectiveFrom? n.actMeta with\n      | some eff => if d0.toYMD ≤ eff.toYMD then [eff] else []",
        "replacement": "    let effL := match effectiveFrom? n.actMeta with\n      | some _ => []",
        "desc": "Игнорирование отложенных дат вступления в силу при проверке поправок ∀ d ≥ d₀",
    },
]


def run_cmd(cmd, cwd, env, timeout=120):
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )


def main():
    env = make_lean_env()
    lake_exe = get_lake_exe(env)
    # Snapshot original file bytes & hashes
    originals = {}
    for m in MUTATIONS:
        fp = LEAN_DIR / m["file"]
        if fp not in originals:
            originals[fp] = fp.read_bytes()
    orig_hashes = {str(fp.relative_to(LEAN_DIR)): sha256_bytes(b) for fp, b in originals.items()}

    results = []
    t_start = time.perf_counter()

    try:
        for m in MUTATIONS:
            fp = LEAN_DIR / m["file"]
            orig_txt = originals[fp].decode("utf-8")
            assert m["target"] in orig_txt, f"Mutation target not found in {m['file']}: {m['target']}"
            mut_txt = orig_txt.replace(m["target"], m["replacement"], 1)
            assert mut_txt != orig_txt

            t0 = time.perf_counter()
            killed_by = None
            detail = ""
            try:
                fp.write_bytes(mut_txt.encode("utf-8"))
                # Stage 1: Lean compiler & proofs (`lake build`) + runtime Tests guards
                b_res = run_cmd([lake_exe, "build"], LEAN_DIR, env, timeout=120)
                if b_res.returncode != 0:
                    killed_by = "LEAN_PROOF_OR_GUARD"
                    err_lines = [l for l in (b_res.stdout + "\n" + b_res.stderr).splitlines() if "error:" in l]
                    detail = err_lines[0][:180] if err_lines else "lake build failed"
                else:
                    t_res = run_cmd([lake_exe, "env", "lean", "RFLaw/Tests.lean"], LEAN_DIR, env, timeout=60)
                    if t_res.returncode != 0:
                        killed_by = "LEAN_TESTS_GUARD"
                        detail = (t_res.stderr or t_res.stdout).strip()[:180]
                    else:
                        # Stage 2: Golden FNS cases
                        g_res = run_cmd([sys.executable, "tools_and_data/golden_fns_verify.py"], ROOT_DIR, env, timeout=60)
                        if g_res.returncode != 0:
                            killed_by = "GOLDEN_FNS_ORACLE"
                            detail = (g_res.stderr or g_res.stdout).strip()[:180]
                        else:
                            # Stage 3: Z3 + Lean Consistency Solver
                            c_res = run_cmd([sys.executable, "tools_and_data/consistency_solver.py"], ROOT_DIR, env, timeout=60)
                            if c_res.returncode != 0:
                                killed_by = "Z3_CONSISTENCY_SOLVER"
                                detail = (c_res.stderr or c_res.stdout).strip()[:180]
                            else:
                                # Stage 4: V4 Arbitrage Hunter & Proof-Carrying Gate
                                a_res = run_cmd([sys.executable, "tools_and_data/arbitrage_hunter.py"], ROOT_DIR, env, timeout=60)
                                if a_res.returncode != 0:
                                    killed_by = "V4_ARBITRAGE_PCC_GATE"
                                    detail = (a_res.stderr or a_res.stdout).strip()[:180]
                                else:
                                    killed_by = "SURVIVED"
            finally:
                fp.write_bytes(originals[fp])

            dt = round(time.perf_counter() - t0, 2)
            print(f"  [{m['id']}] -> {killed_by} ({dt}s)", flush=True)
            results.append(
                {
                    "id": m["id"],
                    "file": m["file"],
                    "desc": m["desc"],
                    "killed": killed_by != "SURVIVED",
                    "killed_by": killed_by,
                    "elapsed_sec": dt,
                    "detail": detail,
                }
            )
    finally:
        # Ensure all original files are restored identically, then rebuild clean binaries/results
        for fp, raw_b in originals.items():
            fp.write_bytes(raw_b)
        post_hashes = {str(fp.relative_to(LEAN_DIR)): sha256_bytes(fp.read_bytes()) for fp in originals}
        assert orig_hashes == post_hashes, f"HASH MISMATCH AFTER RESTORE: {orig_hashes} vs {post_hashes}"
        run_cmd([lake_exe, "build"], LEAN_DIR, env, timeout=120)
        run_cmd([sys.executable, "tools_and_data/golden_fns_verify.py"], ROOT_DIR, env, timeout=60)
        run_cmd([sys.executable, "tools_and_data/consistency_solver.py"], ROOT_DIR, env, timeout=60)
        run_cmd([sys.executable, "tools_and_data/legislative_pr_gate.py"], ROOT_DIR, env, timeout=60)
        run_cmd([sys.executable, "tools_and_data/arbitrage_hunter.py"], ROOT_DIR, env, timeout=60)
        run_cmd([sys.executable, "tools_and_data/citizen_shield_app.py", "--smoke-test"], ROOT_DIR, env, timeout=60)

    killed_count = sum(1 for r in results if r["killed"])
    summary = {
        "total_mutations": len(results),
        "killed_count": killed_count,
        "survived_count": len(results) - killed_count,
        "mutation_score_pct": round(100.0 * killed_count / len(results), 2),
        "all_source_hashes_restored": True,
        "total_elapsed_sec": round(time.perf_counter() - t_start, 2),
        "mutations": results,
    }
    out_file = RES_DIR / "v20_mutation_report.json"
    out_file.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"MUTATION TEST COMPLETE: {killed_count}/{len(results)} killed ({summary['mutation_score_pct']}%)")
    if killed_count != len(results):
        sys.exit(1)


if __name__ == "__main__":
    main()
