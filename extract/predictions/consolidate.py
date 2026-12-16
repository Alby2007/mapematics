"""Part C consolidation: outcome tables per generator, lemma backfill.

- re-parses exact? suggestions for known_in_mathlib rows whose lemma was not
  captured in the first pass (recompiles only those files — few)
- emits data/predictions/outcome_table.json with per-generator counts for the
  top list and the random baseline separately
"""

from __future__ import annotations

import json
import re
import subprocess
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load_jsonl(path):
    p = ROOT / path
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()] if p.exists() else []


def suggestions_from(stdout: str) -> list[str]:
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


def recompile_lemma(prediction_id: str) -> str | None:
    path = ROOT / "lean" / "predictions" / f"{prediction_id}.lean"
    if not path.exists():
        return None
    text = path.read_text(encoding="utf-8")
    if "exact?" not in text:
        return None
    import os
    env = dict(os.environ)
    elan = ROOT / ".tools" / "elan-home"
    env["ELAN_HOME"] = str(elan)
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    try:
        proc = subprocess.run(
            [str(elan / "bin" / "lake.exe"), "env", "lean", f"predictions/{prediction_id}.lean"],
            cwd=ROOT / "lean", env=env, capture_output=True, text=True, timeout=150,
            encoding="utf-8", errors="replace",
        )
    except subprocess.TimeoutExpired:
        return None
    sug = suggestions_from(proc.stdout)
    return sug[0] if sug else None


def main() -> int:
    table = {}
    details = {}
    for listname in ("frozen_v1", "baseline_v1"):
        rows = load_jsonl(f"data/predictions/outcomes_{listname}.jsonl")
        frozen_rows = {r["prediction_id"]: r for r in load_jsonl(f"data/predictions/{listname.replace('frozen', 'frozen').replace('baseline', 'baseline')}.jsonl")}
        per_gen = {}
        for r in rows:
            gen = r.get("generator") or frozen_rows.get(r["prediction_id"], {}).get("generator", "?")
            per_gen.setdefault(gen, Counter())
            oc = r["outcome"]
            if oc == "known_in_mathlib" and (not r.get("lemma") or "unparsed" in str(r.get("lemma"))):
                lemma = recompile_lemma(r["prediction_id"])
                if lemma:
                    r["lemma"] = lemma
                    # rewrite the outcome row with the lemma in place
                    lines = open(ROOT / f"data/predictions/outcomes_{listname}.jsonl", encoding="utf-8").readlines()
                    with open(ROOT / f"data/predictions/outcomes_{listname}.jsonl", "w", encoding="utf-8", newline="\n") as f:
                        for line in lines:
                            row = json.loads(line)
                            if row["prediction_id"] == r["prediction_id"]:
                                row["lemma"] = lemma
                            f.write(json.dumps(row, sort_keys=True) + "\n")
            per_gen[gen][oc] += 1
            details.setdefault(listname, {})[r["prediction_id"]] = r
        table[listname] = {g: dict(c) for g, c in per_gen.items()}

    out = {"table": table,
           "tested": {k: len(v) for k, v in details.items()}}
    (ROOT / "data/predictions/outcome_table.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(table, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
