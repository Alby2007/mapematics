"""Build review/alignment_sample.md: 40 stratified alignments for human review.

Seeded random draw, stratified across labels and confidence buckets.
Each item shows the Judson statement and mathlib statement side by side,
the proposed label, and a blank verdict line.
"""

from __future__ import annotations

import json
import random
from collections import defaultdict
from pathlib import Path

SEED = 20240501


def load_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    alignment = load_jsonl("data/alignment/alignment.jsonl")
    concepts = {c["id"]: c for c in load_jsonl("data/concepts/judson_concepts.jsonl")}
    judson_nodes = {n["id"]: n for n in load_jsonl("data/judson/nodes.jsonl")}
    mathlib_nodes = {}
    with open("data/mathlib/nodes.jsonl", encoding="utf-8") as handle:
        for line in handle:
            node = json.loads(line)
            mathlib_nodes[node["id"]] = node

    def bucket(confidence: float) -> str:
        if confidence >= 0.85:
            return "high"
        if confidence >= 0.6:
            return "mid"
        return "low"

    strata: dict[tuple, list] = defaultdict(list)
    for record in alignment:
        strata[(record["label"], bucket(record["confidence"]))].append(record)

    rng = random.Random(SEED)
    # target: cover every stratum, emphasize aligned over none
    chosen = []
    keys = sorted(strata, key=lambda k: (k[0] == "none", k))
    quotas = {}
    aligned_keys = [k for k in keys if k[0] != "none"]
    none_keys = [k for k in keys if k[0] == "none"]
    for key in aligned_keys:
        quotas[key] = min(len(strata[key]), max(2, round(31 * len(strata[key]) / sum(len(strata[k]) for k in aligned_keys))))
    for key in none_keys:
        quotas[key] = min(len(strata[key]), max(2, round(6 * len(strata[key]) / sum(len(strata[k]) for k in none_keys))))
    for key in keys:
        pool = sorted(strata[key], key=lambda r: r["judson_concept_id"])
        rng.shuffle(pool)
        chosen.extend(pool[: quotas[key]])
    # dedupe and trim/pad to exactly 40
    seen = set()
    final = []
    for record in chosen:
        if record["judson_concept_id"] not in seen:
            seen.add(record["judson_concept_id"])
            final.append(record)
    if len(final) < 40:
        remaining = [r for r in alignment if r["judson_concept_id"] not in seen and r["label"] != "none"]
        rng.shuffle(remaining)
        for record in remaining:
            if len(final) >= 40:
                break
            seen.add(record["judson_concept_id"])
            final.append(record)
    final = final[:40]
    final.sort(key=lambda r: (r["label"], r["judson_concept_id"]))

    lines = [
        "# Alignment review sample",
        "",
        "40 alignments drawn by seeded random (seed 20240501), stratified across",
        "labels and confidence buckets. For each: compare the two statements, then fill",
        "in the `verdict:` line with `ok` (the label and realization are right),",
        "`wrong`, or `unsure`.",
        "",
    ]
    for index, record in enumerate(final, 1):
        concept = concepts[record["judson_concept_id"]]
        defines = next((r for r in concept["realizations"] if r["role"] == "defines"), concept["realizations"][0])
        jnode = judson_nodes[defines["node_id"]]
        jstmt = " ".join((jnode.get("statement") or jnode.get("name") or "").split())[:400]
        lines.append(f"## {index}. `{record['judson_concept_id']}` — proposed: **{record['label']}** (confidence {record['confidence']})")
        lines.append("")
        lines.append(f"Judson ({concept['name']}):")
        lines.append(f"> {jstmt}")
        lines.append("")
        if record["mathlib_realizations"]:
            for realization in record["mathlib_realizations"]:
                mnode = mathlib_nodes.get(realization["node_id"])
                mstmt = " ".join((mnode.get("statement") or "").split())[:400] if mnode else "(node not found)"
                lines.append(f"mathlib `{realization['node_id']}` ({realization['role']}):")
                lines.append(f"> {mstmt or '(no statement)'}")
                lines.append("")
        else:
            lines.append("mathlib: *(no realization — labelled none)*")
            lines.append("")
        lines.append(f"Justification: {record['justification']}")
        lines.append("")
        lines.append("verdict: ")
        lines.append("")

    out = Path("review/alignment_sample.md")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    labels = defaultdict(int)
    for record in final:
        labels[record["label"]] += 1
    print(json.dumps({"written": len(final), "labels": dict(labels)}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
