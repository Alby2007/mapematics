"""Combined analogy ranking across the three detectors (Brief 4 E2).

Method: per-detector min-max normalisation to [0,1], then the equal-weight
mean over the detectors that scored the pair. The structural detector is
included with the same weight even though its null-model comparison showed
no signal — excluding it post hoc would be tuning; the null result is
documented in findings-4.md alongside.

Output: data/bridges/analogies_combined.jsonl — ranked pairs with per-detector
        scores for transparency.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.combined_ranking
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

DETECTORS = {
    "statement": "data/bridges/analogies_statement.jsonl",
    "structural": "data/bridges/analogies_structural.jsonl",
    "mathlib": "data/bridges/analogies_mathlib.jsonl",
}


def load(path):
    rows = {}
    for line in open(ROOT / path, encoding="utf-8"):
        if line.strip():
            r = json.loads(line)
            rows[(r["group_concept"], r["ring_concept"])] = r
    return rows


def normalise(rows):
    if not rows:
        return {}
    scores = [r["score"] for r in rows.values()]
    lo, hi = min(scores), max(scores)
    span = max(hi - lo, 1e-9)
    return {k: (r["score"] - lo) / span for k, r in rows.items()}


def main() -> int:
    data = {name: load(path) for name, path in DETECTORS.items()}
    norms = {name: normalise(rows) for name, rows in data.items()}

    all_pairs = set()
    for rows in data.values():
        all_pairs |= set(rows)

    combined = []
    for pair in all_pairs:
        per_detector = {}
        total, count = 0.0, 0
        for name in DETECTORS:
            if pair in norms[name]:
                per_detector[name] = round(norms[name][pair], 4)
                total += norms[name][pair]
                count += 1
        score = total / count if count else 0.0
        entry = {
            "group_concept": pair[0],
            "ring_concept": pair[1],
            "score": round(score, 4),
            "detectors": per_detector,
            "n_detectors": count,
        }
        # carry the mathlib shared generalisation where present
        if pair in data["mathlib"]:
            entry["shared"] = data["mathlib"][pair].get("shared")
        combined.append(entry)
    combined.sort(key=lambda p: -p["score"])

    out = ROOT / "data/bridges/analogies_combined.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for p in combined:
            fh.write(json.dumps(p, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(combined)} combined pairs; top 15:")
    for p in combined[:15]:
        det = " ".join(f"{k}={v}" for k, v in sorted(p["detectors"].items()))
        print(f"  {p['score']:.3f}  {p['group_concept']} <-> {p['ring_concept']}   [{det}]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
