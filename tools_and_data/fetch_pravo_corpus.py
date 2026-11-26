import json
import pathlib
import re
import subprocess
import sys
import time

BASE_DIR = pathlib.Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "data"
DATA_DIR.mkdir(parents=True, exist_ok=True)
(DATA_DIR / "pravo_pages").mkdir(exist_ok=True)

LOCAL_176_DIR = DATA_DIR / "176_fz_pages"
LOCAL_RUSSIA_LAW_DIR = DATA_DIR / "russia_law"


def curl_get(url: str, out_path: pathlib.Path, retries: int = 3) -> bool:
    if out_path.exists() and out_path.stat().st_size > 100:
        return True
    for attempt in range(retries):
        res = subprocess.run(
            ["curl.exe", "-sSL", "--fail", "--connect-timeout", "15", "--max-time", "45", "-o", str(out_path), url],
            capture_output=True,
            text=True,
        )
        if res.returncode == 0 and out_path.exists() and out_path.stat().st_size > 50:
            return True
        time.sleep(1 + attempt)
    return False


def fetch_pravo_batches():
    summary = {"fz_items": [], "foiv_items": [], "president_items": [], "gov_items": []}
    queries = [
        ("fz", "http://publication.pravo.gov.ru/api/Documents?DocumentTypes=82a8bf1c-3bc7-47ed-827f-7affd43a7f27&PageSize=100&Index={page}", 5),
        ("foiv", "http://publication.pravo.gov.ru/api/Documents?Block=federal_authorities&PageSize=100&Index={page}", 5),
        ("president", "http://publication.pravo.gov.ru/api/Documents?Block=president&PageSize=100&Index={page}", 2),
        ("gov", "http://publication.pravo.gov.ru/api/Documents?Block=government&PageSize=100&Index={page}", 2),
    ]
    for kind, tmpl, max_pages in queries:
        all_items = []
        total_reported = None
        for page in range(1, max_pages + 1):
            out = DATA_DIR / "pravo_pages" / f"{kind}_p{page}.json"
            ok = curl_get(tmpl.format(page=page), out)
            if not ok:
                print(f"[WARN] Failed fetching {kind} page {page}", flush=True)
                break
            data = json.loads(out.read_text(encoding="utf-8"))
            total_reported = data.get("itemsTotalCount")
            items = data.get("items", [])
            all_items.extend(items)
            print(f"[pravo] {kind} p{page}: {len(items)} items (totalReported={total_reported})", flush=True)
        agg_path = DATA_DIR / f"pravo_{kind}_corpus.json"
        agg_path.write_text(
            json.dumps({"totalReported": total_reported, "fetchedCount": len(all_items), "items": all_items}, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        summary[f"{kind}_items"] = len(all_items)

    # Fetch key tax acts metadata (176-ФЗ and 425-ФЗ) locally if missing
    key_acts_path = DATA_DIR / "key_acts_metadata.json"
    if not key_acts_path.exists():
        f425_out = DATA_DIR / "pravo_pages" / "key_425_fz.json"
        f176_out = DATA_DIR / "pravo_pages" / "key_176_fz.json"
        curl_get("http://publication.pravo.gov.ru/api/Documents?Number=425-%D0%A4%D0%97", f425_out)
        curl_get("http://publication.pravo.gov.ru/api/Documents?Number=176-%D0%A4%D0%97", f176_out)
        items_425 = json.loads(f425_out.read_text(encoding="utf-8")).get("items", []) if f425_out.exists() else []
        items_176 = json.loads(f176_out.read_text(encoding="utf-8")).get("items", []) if f176_out.exists() else []
        key_payload = {
            "425_fz_matches": items_425,
            "176_fz_matches": items_176,
            "key_tax_acts": {
                "176_fz_2024": next((x for x in items_176 if x.get("eoNumber") == "0001202407120009"), None),
                "425_fz_2025": next((x for x in items_425 if x.get("eoNumber") == "0001202511280017"), None),
            },
        }
        key_acts_path.write_text(json.dumps(key_payload, ensure_ascii=False, indent=2), encoding="utf-8")

    # Record purely local corpus assets into tools_and_data/data/fetch_manifest.json
    manifest = {
        "pravo_counts": summary,
        "key_acts_metadata_present": key_acts_path.exists(),
        "local_176_fz_pages": len(list(LOCAL_176_DIR.glob("page_*.html"))) if LOCAL_176_DIR.exists() else 0,
        "local_russia_law_files": [p.name for p in sorted(LOCAL_RUSSIA_LAW_DIR.glob("*"))] if LOCAL_RUSSIA_LAW_DIR.exists() else [],
    }
    (DATA_DIR / "fetch_manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
    print("Manifest:", json.dumps(manifest, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    fetch_pravo_batches()
