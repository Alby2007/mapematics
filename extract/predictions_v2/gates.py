"""Well-formedness + circularity gates. Writes one sorry-file per candidate
into lean/predictions_v2/gates/, compiles in parallel, records results."""
import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
ELAN_BIN = ROOT / ".tools" / "elan-home" / "bin"
GATE_DIR = ROOT / "lean" / "predictions_v2" / "gates"


def lean_env():
    import os
    env = dict(os.environ)
    env["ELAN_HOME"] = str(ROOT / ".tools" / "elan-home")
    env["PATH"] = str(ELAN_BIN) + ";" + env.get("PATH", "")
    return env


def write_gate_file(cand):
    GATE_DIR.mkdir(parents=True, exist_ok=True)
    path = GATE_DIR / f"{cand['id']}.lean"
    body = cand["lean_stmt"]
    if ":=" not in body:
        body = body + " := by sorry"
    content = f"import Mathlib\n\n{body}\n"
    path.write_text(content, encoding="utf-8")
    return path


def compile_one(cand, timeout=600):
    path = write_gate_file(cand)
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
        ok = proc.returncode == 0 and "error" not in proc.stdout.lower()
        # lean reports errors on stdout; rc 0 with sorry warnings is success
        errlines = [l for l in proc.stdout.splitlines() if "error" in l.lower()]
        return {"id": cand["id"], "ok": ok and not errlines, "errors": errlines[:4],
                "elapsed": round(time.time() - t0, 1), "stdout_tail": proc.stdout[-400:]}
    except subprocess.TimeoutExpired:
        return {"id": cand["id"], "ok": False, "errors": ["timeout"], "elapsed": timeout, "stdout_tail": ""}


def normalize(stmt):
    """Normalize a Lean statement for circularity comparison: strip binder
    names, whitespace, instance args."""
    s = re.sub(r"\s+", " ", stmt)
    s = re.sub(r"\{[a-zA-Z][a-zA-Z0-9_ ]*:", "{X:", s)  # binder names
    s = re.sub(r"\([a-zA-Z][a-zA-Z0-9_ ]*:", "(X:", s)
    s = re.sub(r"\[inst[a-zA-Z0-9_]*\s*:", "[I:", s)
    return s.strip()


def circularity_check(cand, source_statement=None):
    """Mechanical half of the circularity gate: the translated statement must
    differ from the source statement (normalized). Ambient-change awareness:
    if Ring/Group class tokens differ the statements cannot be identical anyway,
    so identity here is strong evidence of no-op translation."""
    if source_statement:
        if normalize(cand["lean_stmt"]) == normalize(source_statement):
            return {"circular": True, "reason": "identical to source after normalization"}
    # no-op substitution check: the statement must mention at least one target-side token
    target_tokens = ["Ring", "Ideal", "Subalgebra", "Module R", "DivisionRing", "Localization", "Submonoid"]
    if not any(t in cand["lean_stmt"] for t in target_tokens):
        return {"circular": True, "reason": "no target-side structure token present — substitution was a no-op"}
    return {"circular": False}


def run_gates(candidates, workers=6, timeout=600):
    results = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(compile_one, c, timeout): c for c in candidates}
        for fut in as_completed(futs):
            r = fut.result()
            results[r["id"]] = r
            print(f"  {r['id']}: {'OK' if r['ok'] else 'FAIL'} ({r['elapsed']}s)", flush=True)
    return results


if __name__ == "__main__":
    sys.path.insert(0, str(ROOT / "extract" / "predictions_v2" / "authored"))
    import batch1_kernel_hom
    print(f"gate-compiling {len(batch1_kernel_hom.CANDIDATES)} batch-1 candidates...")
    res = run_gates(batch1_kernel_hom.CANDIDATES, workers=6)
    nok = sum(1 for r in res.values() if r["ok"])
    print(f"\n{nok}/{len(res)} well-formed")
    for rid, r in res.items():
        if not r["ok"]:
            print(f"\n--- {rid}:")
            print("\n".join(r["errors"][:3]) or r["stdout_tail"][-300:])
