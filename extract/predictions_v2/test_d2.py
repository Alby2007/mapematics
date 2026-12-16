"""D2: for candidates not known after D1, in top/baseline only:
automation (aesop, simp, decide on small cases) then agent proof then disproof.
This module handles the automation stage; agent and disproof stages are manual
work products committed as files, consolidated by consolidate_d2.py.
"""
import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
ELAN_BIN = ROOT / ".tools" / "elan-home" / "bin"
D2_DIR = ROOT / "lean" / "predictions_v2" / "d2"


def lean_env():
    import os
    env = dict(os.environ)
    env["ELAN_HOME"] = str(ROOT / ".tools" / "elan-home")
    env["PATH"] = str(ELAN_BIN) + ";" + env.get("PATH", "")
    return env


def tactic_file(cand, tactic):
    stmt = cand["lean_stmt"]
    body = re.sub(r":=\s*by\s*sorry\s*$", f":= by {tactic}", stmt, flags=re.S)
    if tactic not in body:
        body = stmt + f" := by {tactic}"
    return f"import Mathlib\n\n{body}\n"


def run_tactic(cand, tactic, timeout=300):
    D2_DIR.mkdir(parents=True, exist_ok=True)
    path = D2_DIR / f"{cand['id']}.{tactic.replace('?', '')}.lean"
    path.write_text(tactic_file(cand, tactic), encoding="utf-8")
    lake = str(ELAN_BIN / "lake.exe") if (ELAN_BIN / "lake.exe").exists() else "lake"
    rel = path.relative_to(ROOT / "lean")
    t0 = time.time()
    try:
        proc = subprocess.run(
            [lake, "env", "lean", str(rel)],
            cwd=ROOT / "lean", env=lean_env(),
            capture_output=True, text=True, timeout=timeout,
            encoding="utf-8", errors="replace",
        )
        out = proc.stdout
        errors = [l for l in out.splitlines() if "error" in l.lower()]
        # success: no errors and no 'unsolved goals'
        closed = proc.returncode == 0 and not errors and "unsolved" not in out.lower()
        m = re.search(r"Try this: ([a-zA-Z0-9_ .']+)", out)
        return {"id": cand["id"], "tactic": tactic, "closed": closed,
                "suggestion": m.group(1) if m else None,
                "elapsed": round(time.time() - t0, 1), "errors": errors[:2]}
    except subprocess.TimeoutExpired:
        return {"id": cand["id"], "tactic": tactic, "closed": False,
                "suggestion": None, "elapsed": timeout, "errors": ["timeout"]}


def run_automation(candidates, workers=5):
    """aesop first; decide only for decidable-looking statements."""
    results = {}
    jobs = []
    for c in candidates:
        jobs.append((c, "aesop"))
        st = c["lean_stmt"]
        if "ZMod" in st and "∀" not in st.split(":=")[0][:80]:
            jobs.append((c, "decide"))
    print(f"automation jobs: {len(jobs)}")
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(run_tactic, c, t): (c, t) for c, t in jobs}
        for fut in as_completed(futs):
            r = fut.result()
            key = (r["id"], r["tactic"])
            results[key] = r
            print(f"  {r['id']}/{r['tactic']}: {'CLOSED' if r['closed'] else 'open'} ({r['elapsed']}s)", flush=True)
    return results


if __name__ == "__main__":
    d1 = json.load(open(ROOT / "data/predictions_v2/d1_results.json"))
    rows = {}
    for f in ("top_v2.jsonl", "baseline_v2.jsonl"):
        for line in open(ROOT / "data/predictions_v2" / f, encoding="utf-8"):
            r = json.loads(line)
            rows[r["id"]] = r
    gaps = [r for rid, r in rows.items()
            if d1.get(rid, {}).get("outcome") not in ("known_in_mathlib", "circular")]
    print(f"D2 automation on {len(gaps)} gap candidates (top+baseline not known after D1)")
    res = run_automation(gaps, workers=5)
    out = {f"{k[0]}|{k[1]}": v for k, v in res.items()}
    json.dump(out, open(ROOT / "data/predictions_v2/d2_automation.json", "w"), indent=1)
    closed = [k for k, v in res.items() if v["closed"]]
    print(f"automation closed: {len(closed)}")
