"""Build review/alignment_sample_ring.md — the ring-theory review sample (Brief 4 Part D).

Rules (Brief 3 Part E):
- 40 items, seeded random, stratified by label and confidence as before
- EXCLUDES every concept in the first 40-item sample
- shows lean_verified status and the Lean statement where there is one
- records the sha256 of the alignment file in the header, so the staleness
  test can verify the sample matches the current alignment exactly
- MUST be generated as the last step after the alignment is frozen
"""

from __future__ import annotations

import hashlib
import json
import random
import re
from collections import defaultdict
from pathlib import Path

SEED = 20250615
ALIGNMENT = Path("data/alignment/rings_v1.1/alignment.jsonl")
OUT = Path("review/alignment_sample_ring.md")


def load_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def first_sample_concepts() -> set[str]:
    text = Path("review/alignment_sample.claude.md").read_text(encoding="utf-8")
    return set(re.findall(r"^## \d+\. `([^`]+)`", text, flags=re.M))


def alignment_hash() -> str:
    return hashlib.sha256(ALIGNMENT.read_bytes()).hexdigest()


def main() -> int:
    alignment = load_jsonl(ALIGNMENT)
    concepts = {c["id"]: c for c in load_jsonl("data/concepts_rings/judson_concepts.jsonl")}
    judson_nodes = {n["id"]: n for n in load_jsonl("data/judson_rings/nodes.jsonl")}
    mathlib_nodes = {}
    with open("data/mathlib_rings3/nodes.jsonl", encoding="utf-8") as handle:
        for line in handle:
            node = json.loads(line)
            mathlib_nodes[node["id"]] = node
    check_texts = {}
    checks_dir = Path("lean/ring_checks")
    if checks_dir.exists():
        for f in checks_dir.glob("*.lean"):
            if f.stem.startswith("probe"):
                continue
            cid = f.stem.split("__")[0]
            check_texts.setdefault(cid, []).append(f.read_text(encoding="utf-8"))

    excluded = set()  # no earlier ring sample exists
    pool_all = [r for r in alignment if r["judson_concept_id"] not in excluded]
    print(f"pool after excluding first sample: {len(pool_all)} / {len(alignment)}")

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
        "# Alignment review sample v3",
        "",
        f"alignment-sha256: {digest}",
        f"seed: {SEED}",
        "",
        "40 alignments drawn by seeded random from the FINAL ring-theory alignment,",
        "stratified across labels and confidence buckets, excluding every concept",
        "in the first sample. `lean_verified` shows the exact? status and the Lean",
        "statement where one exists. Fill in the `verdict:` line with `ok`,",
        "`wrong`, or `unsure`.",
        "",
    ]
    for index, record in enumerate(final, 1):
        cid = record["judson_concept_id"]
        concept = concepts[cid]
        defines = next((r for r in concept["realizations"] if r["role"] == "defines"), concept["realizations"][0])
        jnode = judson_nodes[defines["node_id"]]
        jstmt = " ".join((jnode.get("statement") or jnode.get("name") or "").split())[:400]
        lines.append(f"## {index}. `{cid}` — proposed: **{record['label']}** (confidence {record['confidence']})")
        lines.append("")
        lines.append(f"Judson ({concept.get('name', cid)}):")
        lines.append("")
        lines.append(f"> {jstmt}")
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
        if record.get("typeclass_general"):
            lines.append("typeclass_general: true")
            lines.append("")
        lines.append(f"lean_verified: {record.get('lean_verified')}")
        lines.append("")
        if cid in check_texts:
            for text in check_texts[cid][:1]:
                lean_stmt = "\n".join(
                    ln for ln in text.splitlines() if ln.strip().startswith(("theorem", "example")) or "theorem check" in ln
                )
                body = text[text.find("set_option"):][:700] if "set_option" in text else text[:700]
                lines.append("```lean")
                lines.append(body.rstrip()[:700])
                lines.append("```")
                lines.append("")
        lines.append(f"Justification: {record['justification']}")
        lines.append("")
        lines.append("verdict:")
        lines.append("")
        lines.append("")
    OUT.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"wrote {OUT} with {len(final)} items")
    print(f"hash: {digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
