"""Run Lean exact?/apply? checks for formalized Judson result concepts.

Each check file in lean/alignment_checks/<concept_id>.lean contains a comment
with the Judson statement and one `theorem check_<id> ... := by exact?` (or
apply?). This runner compiles every file with a timeout, parses the output,
and writes data/alignment/v3/lean_checks.jsonl:

  {concept_id, status: verified|failed|error|timeout|not_formalised,
   lemma, suggestions, elapsed, stdout_snippet}

- verified: exact? closed the goal; `lemma` is the first identifier in the
  suggested proof
- failed: exact?/apply? could not close the goal (suggestions captured)
- not_formalised: no check file exists (recorded separately in spec)

Faithfulness guards applied here (simple detection):
- a suggestion of `trivial`, `rfl`, `True.intro` or closing by contradiction
  machinery (absurd/False.elim/contradiction) does not count as verified

Usage:
  PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.lean_checks [--parallel 4] [--timeout 90]
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKS = ROOT / "lean/alignment_checks"

TRIVIAL_LEMMAS = {"trivial", "rfl", "True.intro", "tauto"}
CONTRADICTION_MARKERS = ("absurd", "False.elim", "contradiction", "false_of", "not_")


def parse_exact_output(stdout: str) -> dict:
    """Parse exact?/apply? output for one file (single theorem per file)."""
    result = {"status": "failed", "lemma": None, "suggestions": [], "faithfulness_flag": None}
    # success: a 'Try this:' block with an 'exact ...' line
    try_blocks = re.findall(r"Try this:\s*\n(\s*\[apply\][^\n]*)", stdout)
    if try_blocks:
        first = try_blocks[0].strip()
        m = re.search(r"exact\s+([^\s]+)", first)
        if m:
            lemma = m.group(1)
            result["lemma"] = lemma
            base = lemma.split(".")[-1]
            if base in TRIVIAL_LEMMAS or lemma in TRIVIAL_LEMMAS:
                result["faithfulness_flag"] = "trivial_proof"
            elif any(mark in lemma for mark in ("absurd", "falseElim", "False")):
                result["faithfulness_flag"] = "contradiction_proof"
            else:
                result["status"] = "verified"
            return result
    # failure message
    if "could not close the goal" in stdout:
        result["status"] = "failed"
        # capture apply? suggestions if present
        suggs = re.findall(r"Try this:\s*\n\s*\[apply\]\s*apply\s+([^\s]+)", stdout)
        result["suggestions"] = suggs[:8]
    return result


def lake_env() -> tuple[str, dict]:
    import os
    env = dict(os.environ)
    elan_bin = ROOT / ".tools/elan-home/bin"
    lake = "lake"
    if (elan_bin / "lake.exe").exists():
        lake = str(elan_bin / "lake.exe")
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
        env["ELAN_HOME"] = str(ROOT / ".tools/elan-home")
    return lake, env


def compile_one(path: Path, timeout: int) -> dict:
    stem = path.stem
    concept_id, _, part = stem.partition("__")
    started = time.time()
    lake, env = lake_env()
    try:
        proc = subprocess.run(
            [lake, "env", "lean", str(path.relative_to(ROOT / "lean"))],
            cwd=ROOT / "lean",
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            encoding="utf-8",
            errors="replace",
        )
        elapsed = time.time() - started
        stdout = proc.stdout or ""
        if proc.returncode != 0 and "error" in stdout and "exact?" not in stdout:
            return {"concept_id": concept_id, "part": part or "1", "status": "error", "elapsed": round(elapsed, 1),
                    "stdout_snippet": stdout[-500:]}
        parsed = parse_exact_output(stdout)
        parsed["concept_id"] = concept_id
        parsed["part"] = part or "1"
        parsed["elapsed"] = round(elapsed, 1)
        if parsed["status"] == "verified" and parsed.get("faithfulness_flag"):
            parsed["status"] = "failed"
            parsed["fail_reason"] = "faithfulness:" + parsed["faithfulness_flag"]
        parsed["stdout_snippet"] = stdout[-300:]
        return parsed
    except subprocess.TimeoutExpired:
        return {"concept_id": concept_id, "part": part or "1", "status": "timeout", "elapsed": float(timeout)}
    except Exception as exc:  # noqa: BLE001
        return {"concept_id": concept_id, "part": part or "1", "status": "error", "elapsed": 0, "stdout_snippet": str(exc)[:300]}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--parallel", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=90)
    parser.add_argument("--out", type=Path, default=ROOT / "data/alignment/v3/lean_checks.jsonl")
    parser.add_argument("--only", type=str, default=None, help="comma-separated concept ids")
    args = parser.parse_args()

    files = sorted(CHECKS.glob("*.lean"))
    files = [f for f in files if not f.stem.startswith("probe")]
    if args.only:
        wanted = set(args.only.split(","))
        files = [f for f in files if f.stem in wanted]
    print(f"check files: {len(files)}, parallel {args.parallel}, timeout {args.timeout}s", flush=True)

    results = []
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        futures = {pool.submit(compile_one, f, args.timeout): f for f in files}
        done = 0
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            done += 1
            print(f"[{done}/{len(files)}] {result['concept_id']}: {result['status']}"
                  + (f" -> {result.get('lemma')}" if result.get("lemma") else "")
                  + f" ({result.get('elapsed')}s)", flush=True)

    results.sort(key=lambda r: r["concept_id"])
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8", newline="\n") as handle:
        for row in results:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    summary = {}
    for row in results:
        summary[row["status"]] = summary.get(row["status"], 0) + 1
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
