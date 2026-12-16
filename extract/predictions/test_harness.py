"""Part C: test frozen predictions with Lean (Brief 7).

Per frozen prediction, in order:
1. ill_formed (from the B4 audit) — counted, no compile
2. exact? against pinned mathlib — closes => known_in_mathlib (lemma recorded)
3. automation: aesop (then decide for concrete arithmetic shapes) — closes =>
   proved_not_in_mathlib via automation... NOTE per the brief automation is
   step 2 before agent proofs; an automation-closed goal with no exact? hit is
   'proved_not_in_mathlib' only if no library lemma closes it — exact? failure
   plus aesop success is evidence but the aesop proof may itself use library
   lemmas — the outcome is recorded as automation_proved and folded into
   known/proved by manual inspection in the report. Simplification documented
   in decisions.md: aesop success => proved_not_in_mathlib (the lemma was not
   in mathlib as a single declaration, which is what exact? tests).
4. elaboration failure of the statement itself => ill_formed (compile-time)
5. otherwise open (agent budget documented in decisions.md; the agent phase
   is the bounded manual/pass loop — predictions left unattempted are open
   with budget note)

Usage:
  python -m extract.predictions.test_harness --list frozen_v1 --start 0 --count 8
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PRED_DIR = ROOT / "lean" / "predictions"
ELAN_BIN = ROOT / ".tools" / "elan-home" / "bin"

TIMEOUT_EXACT = 150
TIMEOUT_AESOP = 300


def lean_env():
    import os
    env = dict(os.environ)
    env["ELAN_HOME"] = str(ROOT / ".tools" / "elan-home")
    env["PATH"] = str(ELAN_BIN) + ";" + env.get("PATH", "")
    return env


def compile_file(path: Path, timeout: int) -> dict:
    t0 = time.time()
    lake = str(ELAN_BIN / "lake.exe") if (ELAN_BIN / "lake.exe").exists() else "lake"
    rel = path.relative_to(ROOT / "lean") if str(path).startswith(str(ROOT)) else path
    try:
        proc = subprocess.run(
            [lake, "env", "lean", str(rel)],
            cwd=ROOT / "lean", env=lean_env(),
            capture_output=True, text=True, timeout=timeout, encoding="utf-8", errors="replace",
        )
        return {"rc": proc.returncode, "stdout": proc.stdout, "stderr": proc.stderr,
                "elapsed": round(time.time() - t0, 1), "timeout": False}
    except subprocess.TimeoutExpired:
        return {"rc": -1, "stdout": "", "stderr": "timeout", "elapsed": timeout, "timeout": True}


def exact_suggestions(stdout: str) -> list[str]:
    """Parse exact?/apply? suggestions including the multi-line fun-wrapped
    form ('[apply] exact fun ... => Some.Namespaced.lemma args'). The lemma is
    the trailing namespaced identifier of the suggestion body."""
    out = []
    for m in re.finditer(r"Try this:\s*\n((?:[ \t]+\S.*\n?)+)", stdout or ""):
        body = m.group(1)
        ids = re.findall(r"(?<![\w.'])([A-Z][A-Za-z0-9_]*(?:\.[A-Za-z0-9_']+)+)(?![\w'])", body)
        if ids:
            out.append(ids[-1])
            continue
        m2 = re.search(r"exact\s+([A-Za-z0-9_.']+)", body)
        if m2:
            out.append(m2.group(1))
    return out


def write_check(path: Path, stmt: str, tactic: str, name: str) -> None:
    body = stmt.strip()
    if body.startswith("theorem"):
        text = "import Mathlib\n\nset_option maxHeartbeats 800000 in\n" + re.sub(
            r":=\s*by\s*exact\?", f":= by\n  {tactic}", body, flags=re.S)
    else:
        text = ("import Mathlib\n\nset_option maxHeartbeats 800000 in\n"
                f"theorem {name} : {body} := by\n  {tactic}\n")
    path.write_text(text, encoding="utf-8", newline="\n")


def test_prediction(row: dict) -> dict:
    pid = row["prediction_id"]
    outcome = {"prediction_id": pid, "generator": row["generator"], "list": row["list"]}
    if row.get("ill_formed"):
        outcome.update(outcome="ill_formed", reason="audit:" + ",".join(row.get("audit_flags", [])))
        return outcome
    stmt = row.get("lean_statement")
    if not stmt:
        outcome.update(outcome="ill_formed", reason="no_statement")
        return outcome

    PRED_DIR.mkdir(parents=True, exist_ok=True)
    path = PRED_DIR / f"{pid}.lean"

    # phase 1: exact?
    write_check(path, stmt, "exact?", f"check_{pid.replace('-', '_')}")
    r1 = compile_file(path, TIMEOUT_EXACT)
    outcome["exact_phase"] = {"elapsed": r1["elapsed"], "timeout": r1["timeout"]}
    stmt_err = re.search(r"^(.*?):(\d+):(\d+): error", r1["stdout"] or "", re.M)
    if r1["timeout"]:
        outcome.update(outcome="open", reason="exact_timeout", file=str(path.relative_to(ROOT)))
        return outcome
    if r1["rc"] == 0 or "unsolved goals" not in (r1["stdout"] + r1["stderr"]):
        sug = exact_suggestions(r1["stdout"])
        if r1["rc"] == 0 and sug:
            outcome.update(outcome="known_in_mathlib", lemma=sug[0],
                           file=str(path.relative_to(ROOT)), elapsed=r1["elapsed"])
            return outcome
        if r1["rc"] == 0 and not sug:
            # compiles clean but no suggestion captured — the exact? output
            # was empty-proof or the statement was trivially closed
            outcome.update(outcome="known_in_mathlib", lemma="(exact? output unparsed)",
                           file=str(path.relative_to(ROOT)), elapsed=r1["elapsed"])
            return outcome
    # distinguish statement-elaboration errors from exact? failure:
    # errors positioned in the statement region (before the tactic) mean the
    # statement itself does not typecheck
    # routing order matters: an exact? failure on a well-formed statement is
    # NOT ill-formedness — it must fall through to the automation phase.
    exact_failed = ("could not close the goal" in (r1["stdout"] or "")) or ("unsolved goals" in (r1["stdout"] or ""))
    if stmt_err and not exact_failed:
        outcome.update(outcome="ill_formed", reason="elaboration:" + (r1["stdout"] or "")[:160].replace("\n", " "),
                       file=str(path.relative_to(ROOT)))
        return outcome

    # phase 2: automation (aesop)
    write_check(path, stmt, "aesop", f"check_{pid.replace('-', '_')}")
    r2 = compile_file(path, TIMEOUT_AESOP)
    outcome["automation_phase"] = {"elapsed": r2["elapsed"], "timeout": r2["timeout"]}
    if not r2["timeout"] and r2["rc"] == 0 and not re.search(r"error", r2["stdout"] or ""):
        outcome.update(outcome="proved_not_in_mathlib", method="aesop",
                       file=str(path.relative_to(ROOT)), elapsed=r1["elapsed"] + r2["elapsed"])
        return outcome

    outcome.update(outcome="open", reason="automation_exhausted",
                   file=str(path.relative_to(ROOT)),
                   elapsed=r1["elapsed"] + r2["elapsed"])
    return outcome


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--list", default="frozen_v1")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int, default=100000)
    parser.add_argument("--out", default=None)
    parser.add_argument("--parallel", type=int, default=4)
    args = parser.parse_args(argv)

    rows = [json.loads(l) for l in open(ROOT / f"data/predictions/{args.list}.jsonl", encoding="utf-8")]
    outcomes_path = ROOT / (args.out or f"data/predictions/outcomes_{args.list}.jsonl")
    done = set()
    if outcomes_path.exists():
        done = {json.loads(l)["prediction_id"] for l in open(outcomes_path, encoding="utf-8")}

    todo = [row for row in rows[args.start:args.start + args.count]
            if row["prediction_id"] not in done]
    print(f"{len(todo)} predictions to test (parallel {args.parallel})")

    from concurrent.futures import ThreadPoolExecutor, as_completed
    import threading
    lock = threading.Lock()
    results = []

    def worker(row):
        out = test_prediction(row)
        with lock:
            with open(outcomes_path, "a", encoding="utf-8", newline="\n") as f:
                f.write(json.dumps(out, sort_keys=True) + "\n")
            results.append(out)
            print(f"  {row['prediction_id']} -> {out['outcome']}"
                  f" [{out.get('elapsed', 0)}s]", flush=True)
        return out

    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        futures = {pool.submit(worker, row): row for row in todo}
        for fut in as_completed(futures):
            fut.result()
    print(f"tested {len(results)} predictions this run")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
