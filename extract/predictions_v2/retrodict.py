"""D1 retrodiction: run exact? on all frozen candidates against pinned mathlib.

Per the brief:
- exact? closes => candidate is known_in_mathlib ONLY IF the lemma found is not
  the source declaration or its additive twin, and is genuinely about the
  target concept (recorded). If it IS the source/twin => outcome circular.
- exact? fails => the candidate proceeds to D2 (if in top/baseline) or is
  recorded as not_known (if only in candidates).

Usage: run after freeze 2. Never before — exact? is a truth test.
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
D1_DIR = ROOT / "lean" / "predictions_v2" / "d1"

TWIN_SETS = [
    {"MonoidHom", "AddMonoidHom"}, {"Subgroup", "AddSubgroup"},
    {"IsCyclic", "IsAddCyclic"}, {"MonoidHom.ker", "AddMonoidHom.ker"},
    {"QuotientGroup.Quotient.group", "QuotientAddGroup.Quotient.addGroup"},
    {"Units", "AddUnits"}, {"IsUnit", "IsAddUnit"},
]


def lean_env():
    import os
    env = dict(os.environ)
    env["ELAN_HOME"] = str(ROOT / ".tools" / "elan-home")
    env["PATH"] = str(ELAN_BIN) + ";" + env.get("PATH", "")
    return env


def write_exact_file(cand):
    D1_DIR.mkdir(parents=True, exist_ok=True)
    path = D1_DIR / f"{cand['id']}.lean"
    stmt = cand["lean_stmt"]
    # strip theorem keyword line and re-embody with exact?
    if ":=" not in stmt:
        body = stmt + " := by exact?"
    else:
        body = re.sub(r":=\s*by\s*sorry\s*$", ":= by exact?", stmt, flags=re.S)
        if "exact?" not in body:
            body = stmt + " := by exact?"
    content = f"import Mathlib\n\n{body}\n"
    path.write_text(content, encoding="utf-8")
    return path


def run_exact(cand, timeout=300):
    path = write_exact_file(cand)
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
        # exact? success: "Try this: exact <lemma>" and no error lines about the tactic
        m = re.search(r"Try this: exact ([A-Za-z0-9_.']+)", out)
        errors = [l for l in out.splitlines() if "error" in l.lower()]
        closed = bool(m) and not any("exact?" in e or "unsolved" in e.lower() for e in errors)
        return {"id": cand["id"], "exact_hit": bool(m), "lemma": m.group(1) if m else None,
                "closed": closed, "elapsed": round(time.time() - t0, 1),
                "errors": errors[:3], "raw_tail": out[-300:]}
    except subprocess.TimeoutExpired:
        return {"id": cand["id"], "exact_hit": False, "lemma": None, "closed": False,
                "elapsed": timeout, "errors": ["timeout"], "raw_tail": ""}


def twins_of(name):
    for ts in TWIN_SETS:
        if name in ts:
            return ts - {name}
    return set()


def classify(cand, exact_result):
    """Apply the brief's outcome rules."""
    if not exact_result["closed"]:
        return {"outcome": "not_known", "reason": "exact? found no closing lemma"}
    lemma = exact_result["lemma"]
    src = cand.get("source_decl")
    if src and (lemma == src or lemma in twins_of(src) or src in twins_of(lemma)):
        return {"outcome": "circular", "lemma": lemma,
                "reason": "exact? closed with the source declaration or its twin"}
    return {"outcome": "known_in_mathlib", "lemma": lemma,
            "reason": "closed by non-source lemma; target-concept check recorded in review"}


def run_d1(candidates, workers=6):
    results = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(run_exact, c): c for c in candidates}
        for fut in as_completed(futs):
            r = fut.result()
            c = futs[fut]
            cls = classify(c, r)
            results[r["id"]] = {**r, **cls}
            print(f"  {r['id']}: {cls['outcome']}{(' — ' + r['lemma']) if r.get('lemma') else ''} ({r['elapsed']}s)", flush=True)
    return results


if __name__ == "__main__":
    rows = [json.loads(l) for l in open(ROOT / "data/predictions_v2/candidates_v2.jsonl", encoding="utf-8")]
    print(f"D1 retrodiction on {len(rows)} candidates")
    res = run_d1(rows, workers=6)
    json.dump(res, open(ROOT / "data/predictions_v2/d1_results.json", "w"), indent=1)
    counts = {}
    for r in res.values():
        counts[r["outcome"]] = counts.get(r["outcome"], 0) + 1
    print(counts)
