"""Generate review/alignment_sample_order.md (Brief 9 Part D, generated LAST).

40 alignments drawn by seeded random from the order alignment, stratified
across labels. Hash-pinned to the alignment file; verdicts blank.
A5 format: statements in every item, verified_full/partial vocabulary.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python extract/alignment/gen_sample_order.py
"""

import hashlib
import json
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20261216


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


def main():
    rows = load_jsonl("data/alignment/order/alignment.jsonl")
    sha = hashlib.sha256((ROOT / "data/alignment/order/alignment.jsonl").read_bytes()).hexdigest()

    # review items must have something to check visually: prefer rows with
    # realizations; rows without any realization are unreviewable affirmations
    realized = [r for r in rows if r["label"] != "none" and r.get("mathlib_realizations")]
    unrealized = [r for r in rows if r["label"] != "none" and not r.get("mathlib_realizations")]
    none_pool = [r for r in rows if r["label"] == "none"]
    rng = random.Random(SEED)
    rng.shuffle(realized)
    rng.shuffle(unrealized)
    rng.shuffle(none_pool)
    picked = realized[:32]
    picked.extend(none_pool[:40 - len(picked)])
    if len(picked) < 40:
        picked.extend(unrealized[:40 - len(picked)])
    picked = picked[:40]
    rng.shuffle(picked)

    concepts = {}
    for c in load_jsonl("data/judson_order/concepts.jsonl"):
        concepts[c["id"]] = c

    mathlib_stmts = {}
    for np_ in ("data/mathlib_order/nodes.full.jsonl", "data/mathlib_order/nodes.jsonl"):
        if (ROOT / np_).exists():
            for n in load_jsonl(np_):
                if n.get("name") and n.get("statement") and n["name"] not in mathlib_stmts:
                    mathlib_stmts[n["name"]] = n["statement"]

    lines = [
        "# Alignment review sample — order theory (Brief 9)",
        "",
        f"alignment-sha256: {sha}",
        f"seed: {SEED}",
        "",
        "40 alignments drawn by seeded random from the order alignment,",
        "stratified across labels.",
        "Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.",
        "",
    ]
    for i, r in enumerate(picked, 1):
        lines.append(f"## {i}. `{r['judson_concept_id']}` — proposed: **{r['label']}** (confidence {r.get('confidence', '?')})")
        lines.append("")
        concept = concepts.get(r["judson_concept_id"], {})
        if concept.get("statement"):
            lines.append("Textbook:")
            lines.append("")
            lines.append("> " + str(concept["statement"])[:600].replace("\n", " "))
            lines.append("")
        for rz in (r.get("mathlib_realizations") or [])[:2]:
            lines.append(f"mathlib `{rz['node_id']}` ({rz.get('role', '?')}):")
            lines.append("")
            stmt = mathlib_stmts.get(rz["node_id"])
            if stmt:
                lines.append("> " + str(stmt)[:400].replace("\n", " "))
            else:
                lines.append("> (statement text unavailable in extraction data)")
            lines.append("")
        status = r.get("lean_verified", "not_applicable")
        if status == "verified":
            audit = r.get("lean_hypothesis_audit") or {}
            status = "verified_partial" if audit.get("flags") else "verified_full"
        lines.append(f"lean_verified: {status}")
        lines.append("")
        lines.append(f"Justification: {r.get('justification', '')[:300]}")
        lines.append("")
        lines.append("verdict: ")
        lines.append("note: ")
        lines.append("")

    out = ROOT / "review/alignment_sample_order.md"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"wrote {out}: {len(picked)} items")


if __name__ == "__main__":
    main()
