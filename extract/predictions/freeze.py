"""B3: freeze the prediction lists (Brief 7).

- top 40 of each generator by the frozen ranking formulas, duplicates across
  generators removed (first occurrence kept; generator priority: transfer,
  structural, unification).
- random baseline: 20 per generator, seed 20260217, uniform over each
  generator's full output including rows outside the top lists.
- writes data/predictions/frozen_v1.jsonl and baseline_v1.jsonl, prints sha256.

The hashes must be committed in the freeze commit message and decisions.md
BEFORE any file under lean/predictions/ exists (test_enforced ordering).

Usage: python -m extract.predictions.freeze
"""

from __future__ import annotations

import hashlib
import json
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20260217


def load_jsonl(path):
    p = ROOT / path
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()] if p.exists() else []


def main() -> int:
    gens = {}
    for name in ("transfer", "structural", "unification"):
        rows = load_jsonl(f"data/predictions/gen_{name}.jsonl")
        rows.sort(key=lambda p: -p["score"])
        gens[name] = rows

    frozen = []
    seen = set()
    for name in ("transfer", "structural", "unification"):
        taken = 0
        for p in gens[name]:
            if taken >= 40:
                break
            key = json.dumps(p.get("lean_statement") or p.get("nl_statement"), sort_keys=True)
            if key in seen:
                continue
            seen.add(key)
            row = dict(p)
            row["frozen_rank"] = taken + 1
            row["list"] = "top"
            row["prediction_id"] = f"{name}-t{taken + 1:02d}"
            frozen.append(row)
            taken += 1

    baseline = []
    rng = random.Random(SEED)
    for name in ("transfer", "structural", "unification"):
        pool = gens[name]
        if not pool:
            continue
        idxs = sorted(rng.sample(range(len(pool)), min(20, len(pool))))
        for j, i in enumerate(idxs, 1):
            row = dict(pool[i])
            row["frozen_rank"] = i + 1
            row["list"] = "baseline"
            row["prediction_id"] = f"{name}-b{j:02d}"
            baseline.append(row)

    outdir = ROOT / "data/predictions"
    hashes = {}
    for fname, rows in [("frozen_v1.jsonl", frozen), ("baseline_v1.jsonl", baseline)]:
        path = outdir / fname
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            for r in rows:
                f.write(json.dumps(r, sort_keys=True) + "\n")
        hashes[fname] = hashlib.sha256(path.read_bytes()).hexdigest()
        print(f"{fname}: {len(rows)} rows, sha256 {hashes[fname]}")

    counts = {}
    for r in frozen:
        counts[r["generator"]] = counts.get(r["generator"], 0) + 1
    print("frozen top list per generator:", counts)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
