"""Build review/alignment_sample_ernst.md — the Ernst-to-mathlib review sample (Brief 5).

Same rules as the ring sample: 40 items, seeded random, stratified by label
and confidence, hash-pinned to the frozen Ernst alignment, verdicts blank.
MUST be generated as the last step after the alignment is frozen.
"""

from __future__ import annotations

import hashlib
import json
import random
from collections import defaultdict
from pathlib import Path

SEED = 20250615
ALIGNMENT = Path("data/alignment/ernst/alignment.jsonl")
OUT = Path("review/alignment_sample_ernst.md")


def load_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def alignment_hash() -> str:
    return hashlib.sha256(ALIGNMENT.read_bytes()).hexdigest()


def main() -> int:
    import sys as _sys
    out_path = Path(_sys.argv[1]) if len(_sys.argv) > 1 else OUT
    alignment = load_jsonl(ALIGNMENT)
    concepts = {c["id"]: c for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}
    ernst_nodes = {n["id"]: n for n in load_jsonl("data/ernst_parsed/nodes.jsonl")}
    mathlib_nodes = {}
    with open("data/mathlib_rings3/nodes.jsonl", encoding="utf-8") as handle:
        for line in handle:
            node = json.loads(line)
            mathlib_nodes[node["id"]] = node

    pool_all = list(alignment)

    def bucket(confidence: float) -> str:
        if confidence >= 0.85:
            return "high"
        if confidence >= 0.6:
            return "mid"
        return "low"

    strata: dict[tuple, list] = defaultdict(list)
    for record in pool_all:
        strata[(record["label"], bucket(record["confidence"]))].append(record)

    rng = random.Random(SEED)
    keys = sorted(strata, key=lambda k: (k[0] == "none", k))
    quotas = {}
    aligned_keys = [k for k in keys if k[0] != "none"]
    none_keys = [k for k in keys if k[0] == "none"]
    aligned_total = sum(len(strata[k]) for k in aligned_keys)
    none_total = sum(len(strata[k]) for k in none_keys)
    for key in aligned_keys:
        quotas[key] = min(len(strata[key]), max(2, round(31 * len(strata[key]) / max(aligned_total, 1))))
    for key in none_keys:
        quotas[key] = min(len(strata[key]), max(2, round(6 * len(strata[key]) / max(none_total, 1))))
    chosen = []
    for key in keys:
        pool = sorted(strata[key], key=lambda r: r["judson_concept_id"])
        rng.shuffle(pool)
        chosen.extend(pool[: quotas[key]])
    seen = set()
    final = []
    for record in chosen:
        if record["judson_concept_id"] not in seen:
            seen.add(record["judson_concept_id"])
            final.append(record)
    if len(final) < 40:
        remaining = [r for r in pool_all if r["judson_concept_id"] not in seen and r["label"] != "none"]
        rng.shuffle(remaining)
        for record in remaining:
            if len(final) >= 40:
                break
            seen.add(record["judson_concept_id"])
            final.append(record)
    final = final[:40]
    final.sort(key=lambda r: (r["label"], r["judson_concept_id"]))

    digest = alignment_hash()
    lines = [
        "# Alignment review sample — Ernst to mathlib (Brief 5)",
        "",
        f"alignment-sha256: {digest}",
        f"seed: {SEED}",
        "",
        "40 alignments drawn by seeded random from the FINAL Ernst alignment,",
        "stratified across labels and confidence buckets. Fill in the `verdict:` line with `ok`,",
        "`wrong`, or `unsure`.",
        "",
    ]
    for index, record in enumerate(final, 1):
        cid = record["judson_concept_id"]
        concept = concepts.get(cid)
        if concept is None:
            continue
        defines = next((r for r in concept["realizations"] if r["role"] == "defines"), concept["realizations"][0])
        enode = ernst_nodes.get(defines["node_id"], {})
        estmt = " ".join((enode.get("statement") or enode.get("name") or "").split())[:400]
        lines.append(f"## {index}. `{cid}` — proposed: **{record['label']}** (confidence {record['confidence']})")
        lines.append("")
        lines.append(f"Ernst ({concept.get('name') or cid}):")
        lines.append("")
        lines.append(f"> {estmt}")
        lines.append("")
        if record["mathlib_realizations"]:
            for realization in record["mathlib_realizations"]:
                mnode = mathlib_nodes.get(realization["node_id"])
                mstmt = " ".join(((mnode or {}).get("statement") or "?").split())[:400]
                lines.append(f"mathlib `{realization['node_id']}` ({realization['role']}):")
                lines.append("")
                lines.append(f"> {mstmt}")
                lines.append("")
        else:
            lines.append("mathlib: *(no realization — labelled none)*")
            lines.append("")
        if record.get("convention_mismatch"):
            lines.append(f"convention_mismatch: {record['convention_mismatch']}")
            lines.append("")
        lines.append(f"Justification: {record['justification']}")
        lines.append("")
        lines.append("verdict:")
        lines.append("")
        lines.append("")
    out_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"wrote {out_path} with {len(final)} items")
    print(f"hash: {digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
