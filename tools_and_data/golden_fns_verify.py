import json
import os
import pathlib
import subprocess
import sys

BASE_DIR = pathlib.Path(__file__).resolve().parent
DATA_FILE = BASE_DIR / "data" / "golden_fns_cases.json"
RES_DIR = BASE_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
_CLI_BIN = "rf_cli.exe" if os.name == "nt" else "rf_cli"
CLI_EXE = BASE_DIR.parent / "lean_rf" / ".lake" / "build" / "bin" / _CLI_BIN


def parse_cli_row(line: str) -> dict:
    cols = line.split("\t")
    tag = cols[0]
    if tag == "ENTRY_OK":
        return {
            "effectiveFrom": cols[1],
            "violates": int(cols[2]),
            "minLegal": cols[3],
        }
    if tag == "BIZ_V2":
        return {
            "keptUsnFullYear": int(cols[1]),
            "usnLossMonth": int(cols[2]),
            "finalVatBps": int(cols[3]),
            "usnNetRevKop": int(cols[4]),
            "osnoNetRevKop": int(cols[5]),
            "usnTaxRub": int(cols[6]),
            "profitTaxRub": int(cols[7]),
            "minTaxTriggered": int(cols[8]),
            "vatPayableKop": int(cols[9]),
            "vatPayableRub": int(cols[10]),
            "insuranceYearKop": int(cols[11]),
            "insuranceYearRub": int(cols[12]),
            "totalBurdenRub": int(cols[13]),
            "netProfitKop": int(cols[14]),
        }
    if tag == "NPD_V2":
        return {
            "overLimit": int(cols[1]),
            "npdBaseKop": int(cols[2]),
            "excessNdflKop": int(cols[3]),
            "npdTaxRub": int(cols[4]),
            "ndflTaxRub": int(cols[5]),
            "totalTaxRub": int(cols[6]),
        }
    if tag == "NDFL":
        return {
            "annualSalaryKop": int(cols[1]),
            "appliedDedKop": int(cols[2]),
            "taxSalaryRub": int(cols[3]),
            "taxDividendsRub": int(cols[4]),
            "totalNdflRub": int(cols[5]),
            "netIncomeKop": int(cols[6]),
        }
    raise ValueError(f"Unexpected CLI output: {line}")


def main():
    if not CLI_EXE.exists():
        print(f"ERROR: {CLI_EXE} not found", file=sys.stderr)
        sys.exit(1)

    spec = json.loads(DATA_FILE.read_text(encoding="utf-8"))
    cases = spec["cases"]
    payload = "\n".join(c["cmd"] for c in cases) + "\n"
    proc = subprocess.run(
        [str(CLI_EXE), "batch"],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    out_lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(out_lines) == len(cases), f"Count mismatch: {len(out_lines)} vs {len(cases)}"

    results = []
    passed = 0
    for c, ln in zip(cases, out_lines):
        actual = parse_cli_row(ln)
        mismatches = {}
        for k, exp_v in c["expected"].items():
            act_v = actual.get(k)
            if act_v != exp_v:
                mismatches[k] = {"expected": exp_v, "actual": act_v}
        ok = len(mismatches) == 0
        if ok:
            passed += 1
        results.append(
            {
                "id": c["id"],
                "source": c["source"],
                "ok": ok,
                "expected": c["expected"],
                "actual": actual,
                "mismatches": mismatches,
            }
        )

    summary = {
        "total_cases": len(cases),
        "passed": passed,
        "failed": len(cases) - passed,
        "all_passed": passed == len(cases),
        "cases": results,
    }
    out_file = RES_DIR / "v2_golden_fns.json"
    out_file.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"GOLDEN FNS VERIFY: {passed}/{len(cases)} passed")
    if not summary["all_passed"]:
        for r in results:
            if not r["ok"]:
                print("FAILED:", r["id"], r["mismatches"], file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
