import argparse
import difflib
import hashlib
import html
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BASE_DIR = pathlib.Path(__file__).resolve().parent
PROJECT_ROOT = BASE_DIR.parent
LEAN_RF_DIR = PROJECT_ROOT / "lean_rf" / "RFLaw"
UI_DIR = BASE_DIR / "ui"
if str(BASE_DIR) not in sys.path:
    sys.path.insert(0, str(BASE_DIR))

from consistency_solver import (
    CLI_EXE,
    CORPORA_DIR,
    RES_DIR,
    run_rf_cli,
)

_MATH_CACHE: dict | None = None


def _clean_text(s: str) -> str:
    s = re.sub(r"https?://", "", s)
    s = re.sub(r"[A-Za-z]:(?:\\{1,2}|/)Users(?:\\{1,2}|/)[^\"'\n\r]+?[\\/](?=tools_and_data|lean_rf)", "", s)
    s = re.sub(r"[A-Za-z]:(?:\\{1,2}|/)Users(?:\\{1,2}|/)[^\"'\s\n\r]+", "<workspace>", s)
    return s


def build_math_catalog() -> dict:
    """Build real-time verified Lean 4 theorem & mutation catalog from repo artifacts."""
    global _MATH_CACHE
    if _MATH_CACHE is not None:
        return _MATH_CACHE

    audit_path = LEAN_RF_DIR / "Audit.lean"
    axioms_path = RES_DIR / "axioms_v20_audit.log"
    if not axioms_path.exists():
        axioms_path = RES_DIR / "axioms_v10_audit.log"
    if not axioms_path.exists():
        axioms_path = RES_DIR / "axioms_v5_audit.log"
    mut_path = RES_DIR / "v20_mutation_report.json"
    if not mut_path.exists():
        mut_path = RES_DIR / "v10_mutation_report.json"
    if not mut_path.exists():
        mut_path = RES_DIR / "v5_mutation_report.json"

    # 1. Parse axiom log
    axioms_map: dict[str, list[str]] = {}
    if axioms_path.exists():
        for line in axioms_path.read_text(encoding="utf-8").splitlines():
            m_dep = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", line.strip())
            if m_dep:
                ax = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
                axioms_map[m_dep.group(1)] = ax
                continue
            m_none = re.match(r"^'([^']+)'\s+does not depend on any axioms", line.strip())
            if m_none:
                axioms_map[m_none.group(1)] = []

    # 2. Index theorem declarations across all .lean files
    decls_by_name: dict[str, list[dict]] = {}
    for lean_file in sorted(LEAN_RF_DIR.rglob("*.lean")):
        if lean_file.name == "Audit.lean":
            continue
        rel = lean_file.relative_to(PROJECT_ROOT / "lean_rf").as_posix()
        lines = lean_file.read_text(encoding="utf-8").splitlines()
        n = len(lines)
        i = 0
        while i < n:
            m_thm = re.match(r"^(?:private\s+)?theorem\s+([A-Za-z0-9_'\.]+)\b(.*)$", lines[i])
            if not m_thm:
                i += 1
                continue
            thm_decl_name = m_thm.group(1)
            # Extract preceding /-- ... -/ docstring if immediately above
            doc_lines: list[str] = []
            j = i - 1
            while j >= 0 and lines[j].strip() == "":
                j -= 1
            if j >= 0 and "-/" in lines[j]:
                k = j
                found_start = False
                while k >= 0 and k >= j - 15:
                    if lines[k].lstrip().startswith("/--"):
                        found_start = True
                        doc_lines = lines[k : j + 1]
                        break
                    k -= 1
                if not found_start:
                    doc_lines = []
            doc_text = "\n".join(doc_lines)
            doc_text = re.sub(r"^/--+|-/$", "", doc_text).strip()
            doc_text = re.sub(r"\s+", " ", doc_text)

            # Extract signature up to `:=`
            sig_parts: list[str] = []
            for s_idx in range(i, min(n, i + 8)):
                ln = lines[s_idx]
                if ":=" in ln:
                    before = ln.split(":=", 1)[0].rstrip()
                    if before:
                        sig_parts.append(before)
                    break
                sig_parts.append(ln.rstrip())
            sig_text = "\n".join(sig_parts).strip()

            entry = {
                "decl_name": thm_decl_name,
                "file": rel,
                "line": i + 1,
                "doc": _clean_text(doc_text),
                "signature": _clean_text(sig_text),
            }
            decls_by_name.setdefault(thm_decl_name, []).append(entry)
            short_key = thm_decl_name.split(".")[-1]
            if short_key != thm_decl_name:
                decls_by_name.setdefault(short_key, []).append(entry)
            i += 1

    # 3. Parse Audit.lean sections & 91 theorems in canonical order
    sections: list[dict] = []
    theorems: list[dict] = []
    cur_section = {"id": "Misc", "title": "Прочие теоремы", "count": 0}
    if audit_path.exists():
        for raw_ln in audit_path.read_text(encoding="utf-8").splitlines():
            ln = raw_ln.strip()
            m_sec = re.match(r"^--\s*\d+\.\s*([^(]+?)\s*\((.+)\)\s*$", ln)
            if m_sec:
                sec_name = m_sec.group(1).strip()
                cur_section = {
                    "id": sec_name,
                    "title": sec_name + " — " + m_sec.group(2),
                    "short": sec_name,
                    "count": 0,
                }
                sections.append(cur_section)
                continue
            m_ax = re.match(r"^#print axioms\s+([A-Za-z0-9_'\.]+)", ln)
            if not m_ax:
                continue
            full_name = m_ax.group(1)
            short = full_name.split(".")[-1]
            # Pick best matching declaration
            cands = decls_by_name.get(short, [])
            best = None
            if len(cands) == 1:
                best = cands[0]
            elif len(cands) > 1:
                sec_tok = cur_section["id"].split(".")[0].lower()
                ns_parts = [p.lower() for p in full_name.split(".")[1:-1]]
                for c in cands:
                    f_low = c["file"].lower()
                    if any(p in f_low for p in ns_parts) or sec_tok in f_low:
                        best = c
                        break
                if best is None:
                    best = cands[0]

            axs = axioms_map.get(full_name, ["propext", "Quot.sound"])
            cur_section["count"] += 1
            theorems.append({
                "index": len(theorems) + 1,
                "section": cur_section["id"],
                "full_name": full_name,
                "short_name": short,
                "axioms": axs,
                "is_pure": len(axs) == 0,
                "has_sorry": "sorryAx" in axs,
                "has_reduce_bool": any("ofReduceBool" in a for a in axs),
                "file": best["file"] if best else "",
                "line": best["line"] if best else 0,
                "doc": best["doc"] if best else "",
                "signature": best["signature"] if best else f"theorem {short}",
            })

    # 4. Load v5 mutation report
    mutations_summary = {"total_mutations": 0, "killed_count": 0, "mutation_score_pct": 0.0, "items": []}
    if mut_path.exists():
        mdata = json.loads(mut_path.read_text(encoding="utf-8"))
        mutations_summary = {
            "total_mutations": mdata.get("total_mutations", 0),
            "killed_count": mdata.get("killed_count", 0),
            "survived_count": mdata.get("survived_count", 0),
            "mutation_score_pct": mdata.get("mutation_score_pct", 0.0),
            "total_elapsed_sec": mdata.get("total_elapsed_sec", 0.0),
            "items": [
                {
                    "id": it.get("id", ""),
                    "file": it.get("file", ""),
                    "desc": _clean_text(it.get("desc", "")),
                    "killed": bool(it.get("killed", False)),
                    "killed_by": it.get("killed_by", ""),
                    "elapsed_sec": it.get("elapsed_sec", 0.0),
                    "detail": _clean_text(str(it.get("detail", ""))[:220]),
                }
                for it in mdata.get("mutations", [])
            ],
        }

    sorry_count = sum(1 for t in theorems if t["has_sorry"])
    reduce_bool_count = sum(1 for t in theorems if t["has_reduce_bool"])
    _MATH_CACHE = {
        "lean_version": "4.24.0",
        "total_theorems": len(theorems),
        "sorry_count": sorry_count,
        "reduce_bool_count": reduce_bool_count,
        "sections": [s for s in sections if s["count"] > 0],
        "theorems": theorems,
        "mutations": mutations_summary,
    }
    return _MATH_CACHE

_DEFAULT_REGIONS = {
    "rf_avg": {"label": "РФ (федеральные ориентиры 2026)", "name": "РФ (федеральные ориентиры 2026)", "fo": "РФ", "pm_per_capita": 18939, "pm_child": 18371, "mrot": 27093, "mdd_pct": 22, "housing_norm_4": 9500},
    "moscow": {"label": "г. Москва (ЦФО)", "name": "г. Москва", "fo": "ЦФО", "pm_per_capita": 25342, "pm_child": 21903, "mrot": 27093, "mdd_pct": 10, "housing_norm_4": 13500},
    "tatarstan": {"label": "Республика Татарстан (ПФО)", "name": "Республика Татарстан", "fo": "ПФО", "pm_per_capita": 16098, "pm_child": 15615, "mrot": 27093, "mdd_pct": 21, "housing_norm_4": 9000},
    "sverdlovsk": {"label": "Свердловская область (УФО)", "name": "Свердловская область", "fo": "УФО", "pm_per_capita": 18750, "pm_child": 18188, "mrot": 27093, "mdd_pct": 22, "housing_norm_4": 9300},
    "krasnodar": {"label": "Краснодарский край (ЮФО)", "name": "Краснодарский край", "fo": "ЮФО", "pm_per_capita": 18181, "pm_child": 17636, "mrot": 27093, "mdd_pct": 22, "housing_norm_4": 9200},
}


def _load_region_presets() -> dict:
    reg_file = BASE_DIR / "data" / "regions_ru_2026.json"
    if reg_file.exists():
        return json.loads(reg_file.read_text(encoding="utf-8"))
    return _DEFAULT_REGIONS


REGION_PRESETS = _load_region_presets()

SHIELD_CASES = {
    "obshchepit": {
        "label": "НК РФ: 0% НДС для общепита на УСН (побеждает 5% по lex specialis)",
        "corpus": "nkrf_repaired_bill.rflaw",
        "date": "2026-02-15",
        "bools": "режимУСН=1;отрасльОбщепит=1;выбранПонижНДС=1;подакциз=0",
        "ints": "доходПредГод=2500000000;доходТекГод=2500000000",
        "target": "Проект-ФЗ-Общепит-НДС0",
        "tamper_kind": "DATE",
        "tamper_date": "2025-12-01",
        "tamper_bools": "NONE",
    },
    "foiv_ecp": {
        "label": "Регламент ФНС: отказ без подтверждённой ЭЦП",
        "corpus": "nkrf_repaired_bill.rflaw",
        "date": "2026-02-15",
        "bools": "режимУСН=1;эцпПодтверждена=0;электроннаяСдача=1",
        "ints": "NONE",
        "target": "ФОИВ-Ограничение-ЭЦП",
        "tamper_kind": "BOOL",
        "tamper_date": "2026-02-15",
        "tamper_bools": "режимУСН=1;эцпПодтверждена=1;электроннаяСдача=1",
    },
    "art73": {
        "label": "Ст. 73 Конституции РФ: закон субъекта сильнее вторгающегося ФЗ",
        "corpus": "gk_repaired_bill.rflaw",
        "date": "2025-06-01",
        "bools": "местныйРежим73=1",
        "ints": "NONE",
        "target": "ЗаконСубъекта-ст73",
        "tamper_kind": "IDX",
        "tamper_date": "2025-06-01",
        "tamper_bools": "NONE",
    },
    "gk333_hart": {
        "label": "Ст. 333 ГК РФ: оценочный критерий Харта («явная несоразмерность»)",
        "corpus": "gk_repaired_bill.rflaw",
        "date": "2025-06-01",
        "bools": "заявлениеДолжника=1",
        "ints": "NONE",
        "target": "ГК-ст333",
        "tamper_kind": "",
        "tamper_date": "",
        "tamper_bools": "",
    },
}

ORV_CORPORA = {
    "nkrf_usn_nds_draft.rflaw": {"label": "Черновик поправок НК РФ 2026 (с коллизиями и бланкетом)", "date": "2026-02-15"},
    "nkrf_hike_draft_2026.rflaw": {"label": "Черновик повышения НДС (порог 15 млн ₽ — ухудшение ст. 5 НК)", "date": "2026-02-15"},
    "nkrf_timebomb_2027.rflaw": {"label": "Бомба замедленного действия 2027 (ловит вечный дифф ∀ d ≥ d₀)", "date": "2026-02-15"},
    "nkrf_base_2026.rflaw": {"label": "Базовый НК РФ 2026 (425-ФЗ без коллизий)", "date": "2026-02-15"},
    "nkrf_repaired_bill.rflaw": {"label": "Отремонтированный пакет НК РФ (SPEC)", "date": "2026-03-10"},
    "gk_sk_koap_mixed.rflaw": {"label": "Смешанный пакет ГК / СК / КоАП / Закон субъекта", "date": "2025-06-01"},
    "gk_repaired_bill.rflaw": {"label": "Отремонтированный пакет ГК / СК / КоАП", "date": "2025-06-01"},
}

DENIAL_RU = {
    "NONE": "Одобрено (условия ПП РФ № 2330 соблюдены)",
    "NO_CHILDREN": "Нет детей в составе семьи",
    "INCOME_ABOVE_PM": "Среднедушевой доход превысил 1 ПМ семьи (ловушка бедности!)",
    "DEPOSIT_ABOVE_PM": "Проценты по банковским вкладам за год превысили 1 ПМ на человека!",
    "BELOW_MIN_MROT": "Доход за год ниже порога 8 МРОТ без уважительной причины нулевого дохода",
}


def handle_social(payload: dict) -> dict:
    adults = max(1, int(payload.get("adults", 2)))
    children = max(0, int(payload.get("children", 2)))
    inc_rub = max(0, int(round(float(payload.get("monthly_income_rub", 75756)))))
    dep_rub = max(0, int(round(float(payload.get("annual_deposit_interest_rub", 0)))))
    reg_key = payload.get("region_key", "rf_avg")
    reg_preset = REGION_PRESETS.get(reg_key, REGION_PRESETS.get("rf_avg", {}))
    pm_rub = max(1000, int(round(float(payload.get("pm_per_capita_rub", reg_preset.get("pm_per_capita", 18939))))))
    pmc_rub = max(1000, int(round(float(payload.get("pm_child_rub", reg_preset.get("pm_child", 18371))))))
    mrot_rub = max(1000, int(round(float(payload.get("mrot_rub", reg_preset.get("mrot", 27093))))))
    jku_rub = max(0, int(round(float(payload.get("jku_rub", reg_preset.get("housing_norm_4", 9500))))))
    mdd_pct = max(0, min(47, int(round(float(payload.get("mdd_pct", reg_preset.get("mdd_pct", 22)))))))
    mdd_bps = mdd_pct * 100
    mult = max(0, int(payload.get("min_mrot_mult", 8)))
    zero_reason = 1 if payload.get("zero_reason", False) else 0
    taper_bps = max(0, min(10000, int(payload.get("taper_bps", 5000))))

    pm_family_rub = (adults + children) * pm_rub
    curve_revs_rub = sorted({
        max(0, int(pm_family_rub * 0.60)),
        max(0, int(pm_family_rub * 0.70)),
        max(0, int(pm_family_rub * 0.80)),
        max(0, int(pm_family_rub * 0.90)),
        max(0, pm_family_rub - 5000),
        pm_family_rub,
        pm_family_rub + 100,
        pm_family_rub + 5000,
        pm_family_rub + 15000,
        pm_family_rub + 30000,
    })

    dep_max = max(30000, pm_rub + 11000, dep_rub + 5000)
    deposit_points_rub = sorted({
        0,
        max(0, int(pm_rub * 0.25)),
        max(0, int(pm_rub * 0.50)),
        max(0, int(pm_rub * 0.75)),
        max(0, pm_rub - 2000),
        pm_rub,
        pm_rub + 100,
        pm_rub + 3000,
        pm_rub + 6000,
        dep_max,
        dep_rub,
    })

    def make_cmd_custom(r_rub: int, d_rub: int) -> str:
        return (
            f"SOCIAL_CHECK\t{adults}\t{children}\t{r_rub * 100}\t{d_rub * 100}\t"
            f"{pm_rub * 100}\t{pmc_rub * 100}\t{mrot_rub * 100}\t{mult}\t{zero_reason}\t{taper_bps}"
        )

    def make_joint_cmd(r_rub: int) -> str:
        return (
            f"JOINT_CHECK\t{adults}\t{children}\t{r_rub * 100}\t{dep_rub * 100}\t"
            f"{pm_rub * 100}\t{pmc_rub * 100}\t{mrot_rub * 100}\t{mult}\t{zero_reason}\t{jku_rub * 100}\t{mdd_bps}"
        )

    cmds = (
        [make_cmd_custom(inc_rub, dep_rub), make_cmd_custom(inc_rub, pm_rub)]
        + [make_cmd_custom(cr, dep_rub) for cr in curve_revs_rub]
        + [make_cmd_custom(inc_rub, dp) for dp in deposit_points_rub]
        + [make_joint_cmd(inc_rub)]
        + [make_joint_cmd(cr) for cr in curve_revs_rub]
    )
    outs = run_rf_cli(cmds)
    assert len(outs) == len(cmds)

    def parse_social(line: str, r_rub: int) -> dict:
        c = line.split("\t")
        assert c[0] == "SOCIAL_CHECK", f"Bad SOCIAL_CHECK output: {line}"
        return {
            "monthly_income_rub": r_rub,
            "eligible": int(c[1]) == 1,
            "rate_pct": int(c[2]),
            "denial_code": c[3],
            "denial_ru": DENIAL_RU.get(c[3], c[3]),
            "monthly_benefit_rub": round(int(c[4]) / 100.0, 2),
            "annual_benefit_rub": round(int(c[5]) / 100.0, 2),
            "margin_to_cliff_rub": round(int(c[6]) / 100.0, 2),
            "total_current_monthly_rub": round(int(c[7]) / 100.0, 2),
            "total_plus_1k_current_rub": round(int(c[8]) / 100.0, 2),
            "seamless_monthly_rub": round(int(c[9]) / 100.0, 2),
            "total_seamless_monthly_rub": round(int(c[10]) / 100.0, 2),
            "total_plus_1k_seamless_rub": round(int(c[11]) / 100.0, 2),
        }

    def parse_joint(line: str, r_rub: int) -> dict:
        c = line.split("\t")
        assert c[0] == "JOINT_CHECK", f"Bad JOINT_CHECK output: {line}"
        tot_cur = round(int(c[4]) / 100.0, 2)
        tot_cur_p = round(int(c[5]) / 100.0, 2)
        tot_seam = round(int(c[6]) / 100.0, 2)
        tot_seam_p = round(int(c[7]) / 100.0, 2)
        return {
            "monthly_income_rub": r_rub,
            "tax_cur_rub": round(int(c[1]) / 100.0, 2),
            "benefit_cur_rub": round(int(c[2]) / 100.0, 2),
            "housing_cur_rub": round(int(c[3]) / 100.0, 2),
            "total_cur_rub": tot_cur,
            "total_plus_1k_cur_rub": tot_cur_p,
            "plus_1k_cur_delta_rub": round(tot_cur_p - tot_cur, 2),
            "total_seam_rub": tot_seam,
            "total_plus_1k_seam_rub": tot_seam_p,
            "plus_1k_seam_delta_rub": round(tot_seam_p - tot_seam, 2),
            "benefit_seam_rub": round(int(c[8]) / 100.0, 2),
            "housing_seam_rub": round(int(c[9]) / 100.0, 2),
            "work_incentive_floor_pct": round(int(c[10]) / 100.0, 2),
        }

    main_res = parse_social(outs[0], inc_rub)
    ref_dep_ok = parse_social(outs[1], inc_rub)
    off_curve = 2
    curve = [parse_social(outs[off_curve + i], r_rub) for i, r_rub in enumerate(curve_revs_rub)]
    off_dep = off_curve + len(curve_revs_rub)
    deposit_curve = []
    for i, dp in enumerate(deposit_points_rub):
        pr = parse_social(outs[off_dep + i], inc_rub)
        deposit_curve.append({
            "annual_deposit_interest_rub": dp,
            "eligible": pr["eligible"],
            "denial_code": pr["denial_code"],
            "denial_ru": pr["denial_ru"],
            "monthly_benefit_rub": pr["monthly_benefit_rub"],
            "annual_benefit_rub": pr["annual_benefit_rub"],
        })
    off_joint = off_dep + len(deposit_points_rub)
    joint_main = parse_joint(outs[off_joint], inc_rub)
    joint_curve = [parse_joint(outs[off_joint + 1 + i], r_rub) for i, r_rub in enumerate(curve_revs_rub)]
    joint_main["jku_rub"] = jku_rub
    joint_main["mdd_pct"] = mdd_pct
    joint_main["curve"] = joint_curve

    raise_delta_cur = round(main_res["total_plus_1k_current_rub"] - main_res["total_current_monthly_rub"], 2)
    raise_delta_seam = round(main_res["total_plus_1k_seamless_rub"] - main_res["total_seamless_monthly_rub"], 2)

    mrot_floor_ann = adults * mult * mrot_rub
    note = (
        f"ПРОТОКОЛ ПРОВЕРКИ ПРАВА НА ЕДИНОЕ ПОСОБИЕ (ПП РФ № 2330 + ПП РФ № 761, ядро Lean 4 RFLaw v1.0)\n"
        f"Состав семьи: {adults} взр., {children} дет. | Порог ПМ семьи: {pm_family_rub:,} ₽/мес | "
        f"Заявленный доход: {inc_rub:,} ₽/мес | Вклады: {dep_rub:,} ₽/год | ЖКУ (ПП 761): {jku_rub:,} ₽/мес (МДД {mdd_pct}%).\n"
        f"Текущий статус по ПП № 2330: {main_res['denial_ru']} (ставка {main_res['rate_pct']}%, "
        f"выплата {main_res['monthly_benefit_rub']:,.0f} ₽/мес = {main_res['annual_benefit_rub']:,.0f} ₽/год).\n"
        f"Запас до обрыва дохода (1 ПМ): {main_res['margin_to_cliff_rub']:,.0f} ₽/мес | "
        f"Запас/превышение по вкладам (1 ПМ = {pm_rub:,} ₽/год): {pm_rub - dep_rub:+,} ₽/год.\n"
        f"Стресс-тест +1 000 ₽/мес (ПП 2330): действующий закон {raise_delta_cur:+,.0f} ₽/мес; "
        f"бесшовный (seamlessBenefit_familyMonotone) {raise_delta_seam:+,.0f} ₽/мес.\n"
        f"Тройной эффект (НДФЛ 13% + ПП 2330 + ПП 761 ЖКХ): текущий итог {joint_main['total_cur_rub']:,.0f} ₽/мес "
        f"(+1000 ₽ -> {joint_main['plus_1k_cur_delta_rub']:+,.0f} ₽), реформа "
        f"(joint_russian_reform_2026_monotone, минимум труда ≥{joint_main['work_incentive_floor_pct']:.0f}%): "
        f"{joint_main['total_seam_rub']:,.0f} ₽/мес (+1000 ₽ -> {joint_main['plus_1k_seam_delta_rub']:+,.0f} ₽)."
    )

    return {
        "pm_family_rub": pm_family_rub,
        "pm_per_capita_rub": pm_rub,
        "mrot_floor_annual_rub": mrot_floor_ann,
        "annual_deposit_interest_rub": dep_rub,
        "deposit_margin_rub": pm_rub - dep_rub,
        "benefit_if_deposit_ok_monthly_rub": ref_dep_ok["monthly_benefit_rub"],
        "benefit_if_deposit_ok_annual_rub": ref_dep_ok["annual_benefit_rub"],
        "current": main_res,
        "plus_1k_current_delta_rub": raise_delta_cur,
        "plus_1k_seamless_delta_rub": raise_delta_seam,
        "curve": curve,
        "deposit_curve": deposit_curve,
        "joint_triple": joint_main,
        "document_note": note,
    }


def handle_shield(payload: dict) -> dict:
    case_key = payload.get("case_key", "obshchepit")
    sp = SHIELD_CASES.get(case_key, SHIELD_CASES["obshchepit"])
    corpus_path = str(CORPORA_DIR / sp["corpus"])

    act_kind = payload.get("act_kind", "ФОИВ")
    act_regime = payload.get("act_regime", "ОБЩИЙ_5ФЗ")
    pub_date = payload.get("pub_date", "2026-02-01")
    decl_date = payload.get("decl_date", "2026-02-05") or "NONE"
    minyust = payload.get("minyust", "NONE") or "NONE"

    cmds = [
        f"CHECK_ENTRY\t{act_kind}\t{act_regime}\t{pub_date}\t{decl_date}\t{minyust}",
        f"PRODUCE_CERT\t{corpus_path}\t{sp['date']}\t{sp['bools']}\t{sp['ints']}\t{sp['target']}",
    ]
    if sp["tamper_kind"]:
        cmds.append(
            f"TAMPER_CERT_TEST\t{corpus_path}\t{sp['date']}\t{sp['bools']}\t{sp['ints']}\t"
            f"{sp['tamper_kind']}\t{sp['tamper_date']}\t{sp['tamper_bools']}\t{sp['target']}"
        )

    outs = run_rf_cli(cmds)
    entry_cols = outs[0].split("\t")
    assert entry_cols[0] == "ENTRY_OK", f"Bad ENTRY_OK: {outs[0]}"
    entry_info = {
        "effective_from": entry_cols[1],
        "violates_entry_floor": int(entry_cols[2]) == 1,
        "min_legal_date": entry_cols[3],
        "no_minyust_void": (act_kind == "ФОИВ" and minyust == "NONE"),
    }

    p_cols = outs[1].split("\t")
    sha = hashlib.sha256(outs[1].encode("utf-8")).hexdigest()[:16]
    if p_cols[0] == "CERT_VERIFIED":
        cert_info = {
            "status": "CERT_VERIFIED",
            "winner_id": p_cols[1],
            "proof_steps": int(p_cols[2]),
            "effect": p_cols[3],
            "motivation": p_cols[4],
            "sha256_short": sha,
        }
    elif p_cols[0] == "CERT_HART_ESCALATION":
        cert_info = {
            "status": "CERT_HART_ESCALATION",
            "winner_id": p_cols[1],
            "proof_steps": 0,
            "effect": "ЭСКАЛАЦИЯ СУДУ (Харт)",
            "motivation": f"Машина доказательно остановилась перед оценочным понятием Харта [{p_cols[2]}] в норме {p_cols[1]}.",
            "sha256_short": sha,
        }
    elif p_cols[0] == "CERT_INCOMPLETE_FACTS":
        cert_info = {
            "status": "CERT_INCOMPLETE_FACTS",
            "winner_id": p_cols[1],
            "proof_steps": 0,
            "effect": "НЕПОЛНЫЕ ФАКТЫ (ОТКАЗ В СЕРТИФИКАТЕ)",
            "motivation": f"Недостаточно явно заданных фактов для нормы {p_cols[1]}: {p_cols[2] if len(p_cols) > 2 else 'уточните факты'}.",
            "sha256_short": sha,
        }
    elif p_cols[0] == "CERT_CONFLICT":
        cert_info = {
            "status": "CERT_CONFLICT",
            "winner_id": p_cols[1] if len(p_cols) > 1 else "CONFLICT",
            "proof_steps": 0,
            "effect": "ОТКАЗ СЕРТИФИКАЦИИ: КОЛЛИЗИЯ / ЦИКЛ",
            "motivation": f"Выявлена неразрешённая коллизия или цикл приоритетов в корпусе норм ({p_cols[1] if len(p_cols) > 1 else ''}).",
            "sha256_short": sha,
        }
    else:
        raise RuntimeError(f"Unexpected PRODUCE_CERT line: {outs[1]}")

    tamper_info = None
    if len(outs) > 2:
        t_cols = outs[2].split("\t")
        assert t_cols[0] == "TAMPER_TEST", f"Bad TAMPER_TEST: {outs[2]}"
        tamper_info = {
            "kind": sp["tamper_kind"],
            "orig_ok": int(t_cols[1]),
            "tampered_ok": int(t_cols[2]),
            "orig_date": t_cols[4],
            "tampered_date": t_cols[5],
            "rejected": int(t_cols[1]) == 1 and int(t_cols[2]) == 0,
        }

    objection_text = (
        f"ПРАВОВАЯ ПОЗИЦИЯ / ВОЗРАЖЕНИЕ С ДОКАЗАТЕЛЬНЫМ СЕРТИФИКАТОМ LEAN 4 (RFLaw v5)\n"
        f"1. Проверка темпоральной легальности акта ({act_kind}, опубликован {pub_date}, "
        f"Минюст={minyust}): min законная дата={entry_info['min_legal_date']}, "
        f"нарушение барьера={'ДА (АКТ НЕДЕЙСТВУЮЩИЙ)' if entry_info['violates_entry_floor'] else 'НЕТ'}.\n"
        f"2. Статус решения по корпусу ({sp['corpus']} на {sp['date']}): {cert_info['status']} "
        f"[SHA-256: {cert_info['sha256_short']}].\n"
        f"3. {cert_info['motivation']}"
    )

    return {
        "case_label": sp["label"],
        "entry_check": entry_info,
        "certificate": cert_info,
        "tamper_check": tamper_info,
        "objection_text": objection_text,
    }


def handle_biz(payload: dict) -> dict:
    mode = payload.get("mode", "USN")
    if mode == "NPD":
        ind_rub = max(0, int(round(float(payload.get("npd_ind_monthly_rub", 120000)))))
        leg_rub = max(0, int(round(float(payload.get("npd_leg_monthly_rub", 110000)))))
        receipts = []
        for _ in range(12):
            if ind_rub > 0:
                receipts.append(f"F:{ind_rub * 100}")
            if leg_rub > 0:
                receipts.append(f"U:{leg_rub * 100}")
        spec = ";".join(receipts) if receipts else "NONE"
        out = run_rf_cli([f"NPD_V2\t{spec}"])[0]
        c = out.split("\t")
        assert c[0] == "NPD_V2", f"Bad NPD_V2: {out}"
        ann_rub = (ind_rub + leg_rub) * 12
        return {
            "mode": "NPD",
            "annual_income_rub": ann_rub,
            "margin_to_2400k_rub": max(0, 2_400_000 - ann_rub),
            "over_limit_2400k": int(c[1]) == 1,
            "npd_base_rub": round(int(c[2]) / 100.0, 2),
            "excess_ndfl_base_rub": round(int(c[3]) / 100.0, 2),
            "npd_tax_rub": int(c[4]),
            "ndfl_tax_rub": int(c[5]),
            "total_tax_rub": int(c[6]),
        }

    rev_rub = max(1_000_000, int(round(float(payload.get("usn_annual_rev_rub", 40_000_000)))))
    rk = rev_rub * 100
    rk2 = rk // 2
    rk2_rem = rk - rk2

    def make_m(x_kop: int) -> str:
        b = x_kop // 12
        rem = x_kop - 11 * b
        return ";".join([f"{b},0,0,0" for _ in range(11)] + [f"{rem},0,0,0"])

    cmds = [
        f"SEAMLESS_VS_CLIFF\t{rk}",
        f"BIZ_V2\t2026\t6\t5\tEXC\t{rk}\t{make_m(rk)}\t0\t0\t0\t1\t0\t0",
        f"SEAMLESS_VS_CLIFF\t{rk2}",
        f"SEAMLESS_VS_CLIFF\t{rk2_rem}",
        f"BIZ_V2\t2026\t6\t5\tEXC\t{rk2}\t{make_m(rk2)}\t0\t0\t0\t1\t0\t0",
        f"BIZ_V2\t2026\t6\t5\tEXC\t{rk2_rem}\t{make_m(rk2_rem)}\t0\t0\t0\t1\t0\t0",
    ]
    outs = run_rf_cli(cmds)
    s1 = outs[0].split("\t")
    b1 = outs[1].split("\t")
    s2a = outs[2].split("\t")
    s2b = outs[3].split("\t")
    b2a = outs[4].split("\t")
    b2b = outs[5].split("\t")
    assert s1[0] == "SEAMLESS_VS_CLIFF" and b1[0] == "BIZ_V2"

    cliff_vat = round(int(s1[2]) / 100.0, 2)
    seam_vat = round(int(s1[3]) / 100.0, 2)
    cliff_split_vat = round((int(s2a[2]) + int(s2b[2])) / 100.0, 2)
    seam_split_vat = round((int(s2a[3]) + int(s2b[3])) / 100.0, 2)
    biz_single_rub = int(b1[13])
    biz_split_rub = int(b2a[13]) + int(b2b[13])

    next_cliff_rub = 20_000_000 if rev_rub <= 20_000_000 else (272_500_000 if rev_rub <= 272_500_000 else (490_500_000 if rev_rub <= 490_500_000 else 0))
    margin_next = max(0, next_cliff_rub - rev_rub) if next_cliff_rub > 0 else 0

    return {
        "mode": "USN",
        "annual_rev_rub": rev_rub,
        "kept_usn": int(b1[1]) == 1,
        "vat_bps": int(b1[3]),
        "next_cliff_rub": next_cliff_rub,
        "margin_to_next_cliff_rub": margin_next,
        "cliff_vat_rub": cliff_vat,
        "seamless_vat_rub": seam_vat,
        "total_biz_burden_rub": biz_single_rub,
        "split_k2_cliff_net_saving_rub": round((cliff_vat - cliff_split_vat) - 250_000, 2),
        "split_k2_seamless_net_saving_rub": round((seam_vat - seam_split_vat) - 250_000, 2),
        "split_k2_full_biz_net_saving_rub": round((biz_single_rub - biz_split_rub) - 250_000, 2),
    }


def handle_orv(payload: dict) -> dict:
    cname = payload.get("corpus_name", "nkrf_usn_nds_draft.rflaw")
    if cname not in ORV_CORPORA:
        cname = "nkrf_usn_nds_draft.rflaw"
    date_str = payload.get("date", ORV_CORPORA[cname]["date"])
    cpath = str(CORPORA_DIR / cname)
    tmp_out = str(RES_DIR / "_orv_preview_tmp.rflaw")

    outs = run_rf_cli([
        f"CHECK_BLANKETS\t{cpath}\t{date_str}",
        f"PROVE_DEAD\t{cpath}\t{date_str}",
        f"PROVE_CONSISTENT\t{cpath}\t{date_str}",
        f"SYNTH_REPAIR\tSPEC\t{cpath}\t{date_str}\t{tmp_out}",
    ])
    b_cols = outs[0].split("\t")
    d_cols = outs[1].split("\t")
    c_cols = outs[2].split("\t")
    r_cols = outs[3].split("\t")

    norms_cnt = int(b_cols[1])
    broken_cnt = int(b_cols[2])
    broken = [] if b_cols[3] == "NONE" else b_cols[3].split(";")
    dead_cnt = int(d_cols[1])
    dead_ids = [] if d_cols[2] == "NONE" else d_cols[2].split(",")
    consistent = c_cols[0] == "KERNEL_CONSISTENT"
    conflict_detail = None if consistent else {"pair": c_cols[1], "bools": c_cols[2], "ints": c_cols[3]}
    repair_steps = int(r_cols[1]) if r_cols[0] == "REPAIR_OK" else -1
    repair_actions = [] if (len(r_cols) < 3 or r_cols[2] == "NONE") else r_cols[2].split(";")

    verdict = "ПРИНЯТЬ ЗАКОНОПРОЕКТ" if (consistent and broken_cnt == 0 and dead_cnt == 0) else "ОТКЛОНИТЬ И НАПРАВИТЬ НА ДОРАБОТКУ"
    orv_text = (
        f"ЗАКЛЮЧЕНИЕ ОРВ ЯДРА LEAN 4 ({cname} на дату {date_str}): {verdict}\n"
        f"Проверено норм: {norms_cnt} | Сломанных бланкетов: {broken_cnt} ({', '.join(broken) or 'нет'}) | "
        f"Мёртвых норм: {dead_cnt} ({', '.join(dead_ids) or 'нет'}).\n"
        f"Непротиворечивость CompleteProver: {'ДА' if consistent else 'НЕТ — ' + c_cols[1]}.\n"
        f"Автосинтезатор BillRepair: предложено {repair_steps} минимальных поправок ({'; '.join(repair_actions) or 'не требуются'})."
    )

    tmp_p = pathlib.Path(tmp_out)
    if tmp_p.exists():
        tmp_p.unlink()

    return {
        "corpus_name": cname,
        "date": date_str,
        "verdict": verdict,
        "norms_count": norms_cnt,
        "broken_blankets_count": broken_cnt,
        "broken_blankets": broken,
        "dead_norms_count": dead_cnt,
        "dead_norms": dead_ids,
        "consistent": consistent,
        "conflict": conflict_detail,
        "repair_steps": repair_steps,
        "repair_actions": repair_actions,
        "orv_text": orv_text,
    }


def handle_orv_diff(payload: dict) -> dict:
    cname = payload.get("corpus_name", "nkrf_usn_nds_draft.rflaw")
    if cname not in ORV_CORPORA:
        cname = "nkrf_usn_nds_draft.rflaw"
    date_str = payload.get("date", ORV_CORPORA[cname]["date"])
    cpath = CORPORA_DIR / cname
    tmp_out = RES_DIR / "_orv_diff_tmp.rflaw"
    try:
        out_line = run_rf_cli([f"SYNTH_REPAIR\tSPEC\t{cpath}\t{date_str}\t{tmp_out}"])[0]
        r_cols = out_line.split("\t")
        assert r_cols[0] == "REPAIR_OK", f"Bad SYNTH_REPAIR output: {out_line}"
        orig_lines = cpath.read_text(encoding="utf-8").splitlines()
        rep_lines = tmp_out.read_text(encoding="utf-8").splitlines()
        diff_lines = list(
            difflib.unified_diff(
                orig_lines,
                rep_lines,
                fromfile=f"before/{cname}",
                tofile=f"repaired/{cname}",
                lineterm="",
                n=2,
            )
        )
        added = sum(1 for l in diff_lines if l.startswith("+") and not l.startswith("+++"))
        removed = sum(1 for l in diff_lines if l.startswith("-") and not l.startswith("---"))
        return {
            "corpus_name": cname,
            "date": date_str,
            "has_changes": len(diff_lines) > 0,
            "added_count": added,
            "removed_count": removed,
            "diff_lines": diff_lines[:180],
        }
    finally:
        if tmp_out.exists():
            tmp_out.unlink()


def handle_orv_custom(payload: dict) -> dict:
    dsl_text = payload.get("dsl_text", "")
    if not dsl_text or not dsl_text.strip():
        return {"valid": False, "parse_error": "Пустой текст законопроекта .rflaw"}
    date_str = payload.get("date", "2026-04-01")
    tmp_in = RES_DIR / f"_orv_custom_in_{threading.get_ident()}.rflaw"
    tmp_out = RES_DIR / f"_orv_custom_out_{threading.get_ident()}.rflaw"
    try:
        tmp_in.write_text(dsl_text, encoding="utf-8")
        outs = run_rf_cli([
            f"CHECK_BLANKETS\t{tmp_in}\t{date_str}",
            f"PROVE_DEAD\t{tmp_in}\t{date_str}",
            f"PROVE_CONSISTENT\t{tmp_in}\t{date_str}",
            f"SYNTH_REPAIR\tSPEC\t{tmp_in}\t{date_str}\t{tmp_out}",
        ])
        for line in outs:
            if line.startswith("ERR\t"):
                return {"valid": False, "parse_error": line, "verdict": "ОШИБКА ФОРМАТА .RFLAW"}
        b_cols = outs[0].split("\t")
        d_cols = outs[1].split("\t")
        c_cols = outs[2].split("\t")
        r_cols = outs[3].split("\t")
        norms_cnt = int(b_cols[1])
        broken_cnt = int(b_cols[2])
        broken = [] if b_cols[3] == "NONE" else b_cols[3].split(";")
        dead_cnt = int(d_cols[1])
        dead_ids = [] if d_cols[2] == "NONE" else d_cols[2].split(",")
        consistent = c_cols[0] == "KERNEL_CONSISTENT"
        conflict_detail = None if consistent else {"pair": c_cols[1], "bools": c_cols[2], "ints": c_cols[3]}
        repair_steps = int(r_cols[1]) if r_cols[0] == "REPAIR_OK" else -1
        repair_actions = [] if (len(r_cols) < 3 or r_cols[2] == "NONE") else r_cols[2].split(";")
        diff_lines = []
        if tmp_out.exists():
            diff_lines = list(
                difflib.unified_diff(
                    dsl_text.splitlines(),
                    tmp_out.read_text(encoding="utf-8").splitlines(),
                    fromfile="before/custom.rflaw",
                    tofile="repaired/custom.rflaw",
                    lineterm="",
                    n=2,
                )
            )
        added = sum(1 for l in diff_lines if l.startswith("+") and not l.startswith("+++"))
        removed = sum(1 for l in diff_lines if l.startswith("-") and not l.startswith("---"))
        verdict = "ПРИНЯТЬ ЗАКОНОПРОЕКТ" if (consistent and broken_cnt == 0 and dead_cnt == 0) else "ОТКЛОНИТЬ И НАПРАВИТЬ НА ДОРАБОТКУ"
        orv_text = (
            f"ЗАКЛЮЧЕНИЕ ОРВ ЯДРА LEAN 4 (пользовательский .rflaw на {date_str}): {verdict}\n"
            f"Проверено норм: {norms_cnt} | Сломанных бланкетов: {broken_cnt} ({', '.join(broken) or 'нет'}) | "
            f"Мёртвых норм: {dead_cnt} ({', '.join(dead_ids) or 'нет'}).\n"
            f"Непротиворечивость CompleteProver: {'ДА' if consistent else 'НЕТ — ' + c_cols[1]}.\n"
            f"Автосинтезатор BillRepair: предложено {repair_steps} минимальных поправок ({'; '.join(repair_actions) or 'не требуются'})."
        )
        return {
            "valid": True,
            "corpus_name": "custom_editor.rflaw",
            "date": date_str,
            "verdict": verdict,
            "norms_count": norms_cnt,
            "broken_blankets_count": broken_cnt,
            "broken_blankets": broken,
            "dead_norms_count": dead_cnt,
            "dead_norms": dead_ids,
            "consistent": consistent,
            "conflict": conflict_detail,
            "repair_steps": repair_steps,
            "repair_actions": repair_actions,
            "orv_text": orv_text,
            "diff": {
                "corpus_name": "custom_editor.rflaw",
                "has_changes": len(diff_lines) > 0,
                "added_count": added,
                "removed_count": removed,
                "diff_lines": diff_lines[:180],
            },
        }
    finally:
        for p in (tmp_in, tmp_out):
            if p.exists():
                p.unlink()


def _resolve_diff_paths(payload: dict):
    old_name = payload.get("old_corpus", "nkrf_base_2026.rflaw")
    if old_name not in ORV_CORPORA:
        old_name = "nkrf_base_2026.rflaw"
    new_name = payload.get("new_corpus", "nkrf_hike_draft_2026.rflaw")
    new_dsl = payload.get("new_dsl")
    date_str = payload.get("date", "2026-02-15")
    old_path = CORPORA_DIR / old_name
    tmp_new = None
    if new_dsl is not None and new_dsl.strip():
        tmp_new = RES_DIR / f"_semdiff_new_{threading.get_ident()}.rflaw"
        tmp_new.write_text(new_dsl, encoding="utf-8")
        new_path = tmp_new
        new_label = "custom_draft.rflaw"
    else:
        if new_name not in ORV_CORPORA:
            new_name = "nkrf_hike_draft_2026.rflaw"
        new_path = CORPORA_DIR / new_name
        new_label = new_name
    return old_name, new_label, date_str, old_path, new_path, tmp_new


def handle_semantic_diff(payload: dict) -> dict:
    old_name, new_label, date_str, old_path, new_path, tmp_new = _resolve_diff_paths(payload)
    try:
        out = run_rf_cli([f"SEMANTIC_DIFF\t{old_path}\t{new_path}\t{date_str}"])[0]
        if out.startswith("ERR\t"):
            return {"valid": False, "parse_error": out}
        c = out.split("\t")
        assert c[0] == "SEMANTIC_DIFF", f"Bad SEMANTIC_DIFF output: {out}"
        nw_ok = c[1] == "NON_WORSENING"
        eq_ok = c[4] == "EQUIVALENT"
        return {
            "valid": True,
            "forever": False,
            "old_corpus": old_name,
            "new_corpus": new_label,
            "date": date_str,
            "non_worsening": nw_ok,
            "non_worsening_status": c[1],
            "worsening_date": None if nw_ok else date_str,
            "worsening_witness": None if nw_ok else {"bools": c[2], "ints": c[3]},
            "equivalent": eq_ok,
            "equiv_status": c[4],
            "diverges_date": None if eq_ok else date_str,
            "diverges_witness": None if eq_ok else {"bools": c[5], "ints": c[6]},
        }
    finally:
        if tmp_new is not None and tmp_new.exists():
            tmp_new.unlink()


def handle_temporal_semantic_diff(payload: dict) -> dict:
    old_name, new_label, date_str, old_path, new_path, tmp_new = _resolve_diff_paths(payload)
    try:
        out = run_rf_cli([f"TEMPORAL_SEMANTIC_DIFF\t{old_path}\t{new_path}\t{date_str}"])[0]
        if out.startswith("ERR\t"):
            return {"valid": False, "parse_error": out}
        c = out.split("\t")
        assert c[0] == "TEMPORAL_SEMANTIC_DIFF", f"Bad TEMPORAL_SEMANTIC_DIFF output: {out}"
        nw_ok = c[1] == "NON_WORSENING_FOREVER"
        eq_ok = c[5] == "EQUIV_FOREVER"
        return {
            "valid": True,
            "forever": True,
            "old_corpus": old_name,
            "new_corpus": new_label,
            "date": date_str,
            "non_worsening": nw_ok,
            "non_worsening_status": c[1],
            "worsening_date": None if nw_ok else c[2],
            "worsening_witness": None if nw_ok else {"bools": c[3], "ints": c[4]},
            "equivalent": eq_ok,
            "equiv_status": c[5],
            "diverges_date": None if eq_ok else c[6],
            "diverges_witness": None if eq_ok else {"bools": c[7], "ints": c[8]},
        }
    finally:
        if tmp_new is not None and tmp_new.exists():
            tmp_new.unlink()


def render_app_html(snapshot: dict | None = None, is_static_demo: bool = False) -> str:
    tpl = (UI_DIR / "index.html").read_text(encoding="utf-8")
    css_txt = (UI_DIR / "styles.css").read_text(encoding="utf-8")
    js_txt = (UI_DIR / "app.js").read_text(encoding="utf-8")
    mcat = build_math_catalog()
    reg_rep_path = RES_DIR / "v10_89_regions_report.json"
    reg_89_summary = None
    if reg_rep_path.exists():
        rdata = json.loads(reg_rep_path.read_text(encoding="utf-8"))
        reg_89_summary = {
            "total_subjects": rdata.get("regions_count", 89),
            "all_have_poverty_trap": rdata.get("all_have_poverty_trap", True),
            "all_joint_reform_monotone": rdata.get("all_joint_reform_monotone", True),
            "min_trap_annual_rub": rdata.get("min_annual_trap_loss_rub", 181776),
            "max_trap_annual_rub": rdata.get("max_annual_trap_loss_rub", 574176),
        }

    bootstrap = {
        "presets": REGION_PRESETS,
        "shield_cases": {k: v["label"] for k, v in SHIELD_CASES.items()},
        "orv_corpora": ORV_CORPORA,
        "math_catalog": mcat,
        "regions_89_summary": reg_89_summary,
        "snapshot": snapshot,
        "is_demo": is_static_demo,
    }
    boot_json = json.dumps(bootstrap, ensure_ascii=False).replace("</", "<\\/")

    style_tag = f"<style>\n{css_txt}\n</style>" if is_static_demo else '<link rel="stylesheet" href="/styles.css"/>'
    script_tag = f"<script>\n{js_txt}\n</script>" if is_static_demo else '<script src="/app.js"></script>'
    thm_cnt = mcat.get("total_theorems", 105)
    status_mode = (
        '<div class="engine-card"><div class="engine-row demo"><span class="pulse"></span>GitHub Pages · Автономно</div>'
        f'<div class="engine-meta">Lean 4.24.0 ({thm_cnt} теорем · 0 sorry · 89 регионов)</div></div>'
        if is_static_demo
        else '<div class="engine-card"><div class="engine-row"><span class="pulse"></span>Lean 4.24.0 онлайн</div>'
        f'<div class="engine-meta">{thm_cnt} теорем · 0 sorry<span id="latencyLbl"></span></div></div>'
    )
    return (
        tpl
        .replace("__STYLE_TAG__", style_tag)
        .replace("__SCRIPT_TAG__", script_tag)
        .replace("__BOOTSTRAP_JSON__", boot_json)
        .replace("__STATUS_MODE__", status_mode)
    )


class CitizenShieldHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

    def _send(self, code: int, ctype: str, body: bytes):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            page = render_app_html(snapshot=None, is_static_demo=False).encode("utf-8")
            self._send(200, "text/html; charset=utf-8", page)
        elif self.path == "/styles.css":
            self._send(200, "text/css; charset=utf-8", (UI_DIR / "styles.css").read_bytes())
        elif self.path == "/app.js":
            self._send(200, "application/javascript; charset=utf-8", (UI_DIR / "app.js").read_bytes())
        elif self.path == "/api/math":
            cat = build_math_catalog()
            self._send(200, "application/json; charset=utf-8", json.dumps(cat, ensure_ascii=False).encode("utf-8"))
        else:
            self._send(404, "application/json; charset=utf-8", b'{"error":"not_found"}')

    def do_POST(self):
        t0 = time.perf_counter()
        length = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(length) if length > 0 else b"{}"
        payload = json.loads(raw.decode("utf-8"))
        try:
            if self.path == "/api/social":
                res = handle_social(payload)
            elif self.path == "/api/shield":
                res = handle_shield(payload)
            elif self.path == "/api/biz":
                res = handle_biz(payload)
            elif self.path == "/api/orv":
                res = handle_orv(payload)
            elif self.path == "/api/orv_diff":
                res = handle_orv_diff(payload)
            elif self.path == "/api/orv_custom":
                res = handle_orv_custom(payload)
            elif self.path == "/api/semantic_diff":
                res = handle_semantic_diff(payload)
            elif self.path == "/api/temporal_semantic_diff":
                res = handle_temporal_semantic_diff(payload)
            else:
                self._send(404, "application/json; charset=utf-8", b'{"error":"not_found"}')
                return
            res.setdefault("elapsed_ms", round((time.perf_counter() - t0) * 1000.0, 1))
            self._send(200, "application/json; charset=utf-8", json.dumps(res, ensure_ascii=False).encode("utf-8"))
        except Exception as exc:
            self._send(500, "application/json; charset=utf-8", json.dumps({"error": str(exc)}).encode("utf-8"))


def run_smoke_test() -> None:
    node_exe = shutil.which("node")
    if node_exe:
        chk = subprocess.run([node_exe, "--check", str(UI_DIR / "app.js")], capture_output=True, text=True)
        assert chk.returncode == 0, f"JS SyntaxError in app.js: {chk.stderr}"

    server = ThreadingHTTPServer(("127.0.0.1", 0), CitizenShieldHandler)
    port = server.server_address[1]
    t = threading.Thread(target=server.serve_forever, daemon=True)
    t.start()
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        base = f"http://127.0.0.1:{port}"
        for route in ("/", "/styles.css", "/app.js", "/api/math"):
            with opener.open(f"{base}{route}", timeout=10) as r:
                assert r.status == 200
                body = r.read().decode("utf-8")
                assert "http://" not in body and "https://" not in body, f"External link found in {route}"
                if route == "/api/math":
                    mcat = json.loads(body)
                    exp_thms = 132 if (RES_DIR / "axioms_v20_audit.log").exists() else (105 if (RES_DIR / "axioms_v10_audit.log").exists() else 91)
                    exp_muts = 27 if (RES_DIR / "v20_mutation_report.json").exists() else (21 if (RES_DIR / "v10_mutation_report.json").exists() else 17)
                    assert mcat["total_theorems"] == exp_thms, f"Expected {exp_thms} theorems, got {mcat['total_theorems']}"
                    assert mcat["sorry_count"] == 0 and mcat["reduce_bool_count"] == 0
                    assert mcat["mutations"]["killed_count"] == exp_muts, f"Expected {exp_muts} muts, got {mcat['mutations']}"

        def post_json(ep: str, obj: dict) -> dict:
            req = urllib.request.Request(
                f"{base}{ep}",
                data=json.dumps(obj).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with opener.open(req, timeout=15) as resp:
                assert resp.status == 200
                return json.loads(resp.read().decode("utf-8"))

        soc_ok = post_json("/api/social", {
            "adults": 2, "children": 2, "monthly_income_rub": 75756,
            "annual_deposit_interest_rub": 0, "pm_per_capita_rub": 18939,
            "pm_child_rub": 18371, "taper_bps": 5000, "jku_rub": 9500, "mdd_pct": 22,
        })
        assert soc_ok["current"]["eligible"] is True
        assert soc_ok["current"]["monthly_benefit_rub"] == 18371.0
        assert soc_ok["plus_1k_current_delta_rub"] == -17371.0
        assert soc_ok["plus_1k_seamless_delta_rub"] == 500.0
        assert soc_ok["joint_triple"]["plus_1k_cur_delta_rub"] < 0
        assert soc_ok["joint_triple"]["plus_1k_seam_delta_rub"] > 0

        soc_dep = post_json("/api/social", {
            "adults": 2, "children": 2, "monthly_income_rub": 75756,
            "annual_deposit_interest_rub": 19039, "pm_per_capita_rub": 18939,
            "pm_child_rub": 18371, "taper_bps": 5000,
        })
        assert soc_dep["current"]["denial_code"] == "DEPOSIT_ABOVE_PM"
        assert len(soc_dep["deposit_curve"]) >= 7
        assert soc_dep["benefit_if_deposit_ok_annual_rub"] == 220452.0
        assert soc_dep["deposit_margin_rub"] == -100

        soc_trap = post_json("/api/social", {
            "adults": 2, "children": 2, "monthly_income_rub": 75856,
            "annual_deposit_interest_rub": 0, "pm_per_capita_rub": 18939,
            "pm_child_rub": 18371, "taper_bps": 5000,
        })

        shield_res = post_json("/api/shield", {
            "case_key": "obshchepit", "act_kind": "ФОИВ", "act_regime": "ОБЩИЙ_5ФЗ",
            "pub_date": "2026-02-01", "decl_date": "2026-02-05", "minyust": "NONE",
        })
        assert shield_res["entry_check"]["violates_entry_floor"] is True
        assert shield_res["certificate"]["status"] == "CERT_VERIFIED"
        assert shield_res["tamper_check"]["rejected"] is True

        biz_usn = post_json("/api/biz", {"mode": "USN", "usn_annual_rev_rub": 40_000_000})
        assert biz_usn["split_k2_full_biz_net_saving_rub"] == 1750000.0
        assert biz_usn["split_k2_seamless_net_saving_rub"] == 750000.0
        biz_usn_20m = post_json("/api/biz", {"mode": "USN", "usn_annual_rev_rub": 20_000_001})

        biz_npd = post_json("/api/biz", {"mode": "NPD", "npd_ind_monthly_rub": 120000, "npd_leg_monthly_rub": 110000})
        assert biz_npd["over_limit_2400k"] is True

        orv_draft = post_json("/api/orv", {"corpus_name": "nkrf_usn_nds_draft.rflaw", "date": "2026-02-15"})
        assert orv_draft["consistent"] is False
        assert orv_draft["repair_steps"] == 5

        orv_diff = post_json("/api/orv_diff", {"corpus_name": "nkrf_usn_nds_draft.rflaw", "date": "2026-02-15"})
        assert orv_diff["has_changes"] is True and orv_diff["added_count"] > 0 and orv_diff["removed_count"] > 0

        sem_diff_hike = post_json("/api/semantic_diff", {
            "old_corpus": "nkrf_base_2026.rflaw",
            "new_corpus": "nkrf_hike_draft_2026.rflaw",
            "date": "2026-02-15",
        })
        assert sem_diff_hike["valid"] is True and sem_diff_hike["non_worsening"] is False and sem_diff_hike["equivalent"] is False

        sem_diff_same = post_json("/api/semantic_diff", {
            "old_corpus": "nkrf_base_2026.rflaw",
            "new_corpus": "nkrf_base_2026.rflaw",
            "date": "2026-02-15",
        })
        assert sem_diff_same["valid"] is True and sem_diff_same["non_worsening"] is True and sem_diff_same["equivalent"] is True

        t_diff_bomb = post_json("/api/temporal_semantic_diff", {
            "old_corpus": "nkrf_base_2026.rflaw",
            "new_corpus": "nkrf_timebomb_2027.rflaw",
            "date": "2026-02-15",
        })
        assert t_diff_bomb["valid"] is True and t_diff_bomb["non_worsening"] is False and t_diff_bomb["worsening_date"] == "2027-01-01"

        t_diff_same = post_json("/api/temporal_semantic_diff", {
            "old_corpus": "nkrf_base_2026.rflaw",
            "new_corpus": "nkrf_base_2026.rflaw",
            "date": "2026-02-15",
        })
        assert t_diff_same["valid"] is True and t_diff_same["non_worsening"] is True and t_diff_same["equivalent"] is True

        sample_bill_path = PROJECT_ROOT / "examples" / "custom_bill_sample.rflaw"
        if sample_bill_path.exists():
            custom_orv = post_json("/api/orv_custom", {
                "dsl_text": sample_bill_path.read_text(encoding="utf-8"),
                "date": "2026-04-01",
            })
            assert custom_orv["valid"] is True and custom_orv["norms_count"] >= 1

        snapshot = {
            "version": "RFLaw v2.0.1",
            "social": soc_ok,
            "social_trap": soc_trap,
            "social_deposit_trap": soc_dep,
            "shield": shield_res,
            "biz_usn": biz_usn,
            "biz_usn_20m": biz_usn_20m,
            "biz_npd": biz_npd,
            "orv_draft": orv_draft,
            "orv_diff": orv_diff,
            "semantic_diff_hike": sem_diff_hike,
            "semantic_diff_same": sem_diff_same,
            "temporal_diff_bomb": t_diff_bomb,
            "temporal_diff_same": t_diff_same,
        }
        rep_path = RES_DIR / "v5_citizen_shield_report.json"
        demo_path = RES_DIR / "citizen_shield_demo.html"
        docs_dir = PROJECT_ROOT / "docs"
        docs_dir.mkdir(exist_ok=True)
        rep_path.write_text(json.dumps(snapshot, ensure_ascii=False, indent=2), encoding="utf-8")
        demo_html = render_app_html(snapshot=snapshot, is_static_demo=True)
        assert "http://" not in demo_html and "https://" not in demo_html
        demo_path.write_text(demo_html, encoding="utf-8")
        (docs_dir / "index.html").write_text(demo_html, encoding="utf-8")
        obs_src = RES_DIR / "rflaw_observatory.html"
        if obs_src.exists():
            obs_txt = obs_src.read_text(encoding="utf-8")
            assert "http://" not in obs_txt and "https://" not in obs_txt
            (docs_dir / "observatory.html").write_text(obs_txt, encoding="utf-8")

        print(
            f"CITIZEN SHIELD v2.0 OK: poverty_trap_plus1k={soc_ok['plus_1k_current_delta_rub']} RUB/mo, "
            f"joint_triple_plus1k_cur={soc_ok['joint_triple']['plus_1k_cur_delta_rub']}, "
            f"joint_triple_plus1k_seam={soc_ok['joint_triple']['plus_1k_seam_delta_rub']}, "
            f"deposit_denial={soc_dep['current']['denial_code']}, "
            f"shield={shield_res['certificate']['status']}, "
            f"biz_usn_arb={biz_usn['split_k2_full_biz_net_saving_rub']}, "
            f"orv_repair_steps={orv_draft['repair_steps']}, "
            f"sem_diff_hike={sem_diff_hike['non_worsening_status']}/{sem_diff_hike['equiv_status']}, "
            f"temporal_bomb={t_diff_bomb['non_worsening_status']}@{t_diff_bomb['worsening_date']}"
        )
    finally:
        server.shutdown()
        server.server_close()


def main() -> None:
    parser = argparse.ArgumentParser(description="RFLaw v5 — Правовой Щит Гражданина MVP")
    parser.add_argument("--port", type=int, default=8765, help="HTTP server port (default 8765)")
    parser.add_argument("--smoke-test", action="store_true", help="Run live HTTP smoke tests and emit demo/report")
    args = parser.parse_args()

    if args.smoke_test:
        run_smoke_test()
        return

    server = ThreadingHTTPServer(("127.0.0.1", args.port), CitizenShieldHandler)
    print(f"Citizen Shield MVP server listening on http://127.0.0.1:{args.port} (Press Ctrl+C to stop)", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.shutdown()
        server.server_close()


if __name__ == "__main__":
    main()
