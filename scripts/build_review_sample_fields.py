"""Build review/alignment_sample_fields.md (Brief 6 Part B).

40 items, seeded random, stratified by label and confidence, drawn from the
fields_v1 alignment (field-theory/linear-algebra rows only). Shows the
coverage claims for result rows and the lean_verified status with the check
statement where one exists. Hash-pinned to the alignment file; verdicts blank.
MUST be generated as the last step after the alignment is frozen.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python scripts/build_review_sample_fields.py
"""

from __future__ import annotations

import hashlib
import json
import random
from collections import defaultdict
from pathlib import Path

SEED = 20260614
ALIGNMENT = Path("data/alignment/fields_v1/alignment.jsonl")
OUT = Path("review/alignment_sample_fields.md")


def load_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    import sys as _sys
    out_path = Path(_sys.argv[1]) if len(_sys.argv) > 1 else OUT
    alignment = load_jsonl(ALIGNMENT)
    concepts = {c["id"]: c for c in load_jsonl("data/concepts_fields/judson_concepts.jsonl")}
    judson_nodes = {n["id"]: n for n in load_jsonl("data/judson_fields/nodes.jsonl")}
    mathlib_nodes = {}
    with open("data/mathlib_fields1/nodes.full.jsonl", encoding="utf-8") as handle:
        for line in handle:
            if line.strip():
                node = json.loads(line)
                mathlib_nodes[node["id"]] = node
    check_texts = {}
    checks_dir = Path("lean/fields_checks")
    if checks_dir.exists():
        for f in checks_dir.glob("*.lean"):
            cid = f.stem.split("__")[0]
            check_texts.setdefault(cid, []).append(f.read_text(encoding="utf-8"))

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
        remaining = [r for r in alignment if r["judson_concept_id"] not in seen and r["label"] != "none"]
        rng.shuffle(remaining)
        for record in remaining:
            if len(final) >= 40:
                break
            seen.add(record["judson_concept_id"])
            final.append(record)
    final = final[:40]
    final.sort(key=lambda r: (r["label"], r["judson_concept_id"]))

    digest = hashlib.sha256(ALIGNMENT.read_bytes()).hexdigest()
    lines = [
        "# Alignment review sample — fields / linear algebra (Brief 6)",
        "",
        f"alignment-sha256: {digest}",
        f"seed: {SEED}",
        "",
        "40 alignments drawn by seeded random from the FINAL fields_v1 alignment,",
        "stratified across labels and confidence buckets. `lean_verified` uses the",
        "audited vocabulary (verified_full / verified_partial / not_formalised).",
        "Result rows show the coverage claims. Fill in the `verdict:` line with",
        "`ok`, `wrong`, or `unsure`.",
        "",
    ]
    for index, record in enumerate(final, 1):
        cid = record["judson_concept_id"]
        concept = concepts.get(cid)
        if concept is None:
            continue
        defines = next((r for r in concept["realizations"] if r["role"] == "defines"), concept["realizations"][0])
        jnode = judson_nodes.get(defines["node_id"], {})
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
                mstmt = " ".join(((mnode or {}).get("statement") or "(boundary node — no statement in scope)").split())[:400]
                lines.append(f"mathlib `{realization['node_id']}` ({realization['role']}):")
                lines.append("")
                lines.append(f"> {mstmt}")
                lines.append("")
        else:
            lines.append("mathlib: *(no realization — labelled none)*")
            lines.append("")
        coverage = record.get("coverage")
        if coverage:
            lines.append("coverage claims:")
            for claim in coverage.get("claims", []):
                marker = claim.get("realization") or "—"
                lines.append(f"- {claim['text']}  ->  {marker}")
            lines.append("")
        if record.get("typeclass_general"):
            lines.append("typeclass_general: true")
            lines.append("")
        lines.append(f"lean_verified: {record.get('lean_verified')}")
        lines.append("")
        if cid in check_texts:
            for text in check_texts[cid][:1]:
                body = text[text.find("set_option"):] if "set_option" in text else text
                if not body.strip():
                    body = text
                lines.append("```lean")
                lines.append(body.rstrip()[:700])
                lines.append("```")
                lines.append("")
        lines.append(f"Justification: {record['justification']}")
        lines.append("")
        lines.append("verdict:")
        lines.append("")

    OUT.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"wrote {out_path} with {len(final)} items, sha256 {digest[:16]}…")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
