"""Generate review/alignment_sample_fields_v3.md (Brief 8, generated LAST).

40 alignments drawn by seeded random from the FINAL fields_v3 alignment,
stratified across labels, EXCLUDING the items of the first two fields
samples. Hash-pinned to the v3 alignment file; verdicts blank.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python extract/alignment/gen_sample_fields_v3.py
"""

import hashlib
import json
import random
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20261216


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


def main():
    rows = load_jsonl("data/alignment/fields_v3/alignment.jsonl")
    sha = hashlib.sha256((ROOT / "data/alignment/fields_v3/alignment.jsonl").read_bytes()).hexdigest()

    excluded = set()
    for sample in ("review/alignment_sample_fields.md", "review/alignment_sample_fields_v2.md"):
        text = (ROOT / sample).read_text(encoding="utf-8")
        excluded |= set(re.findall(r"^## \d+\. `([a-z0-9_-]+)`", text, re.M))

    pool = [r for r in rows if r["judson_concept_id"] not in excluded and r["label"] != "none"]
    none_pool = [r for r in rows if r["judson_concept_id"] not in excluded and r["label"] == "none"]

    rng = random.Random(SEED)
    rng.shuffle(pool)
    rng.shuffle(none_pool)

    by_label = {}
    for r in pool:
        by_label.setdefault(r["label"], []).append(r)

    picked = []
    # pool reality after exclusions: 13 exact, 6 reformulated, 0 more_general/partial.
    # Take all remaining non-none rows (the alignment's affirmative claims) and fill
    # to 40 with none rows — absence validation is itself review-critical since
    # false absences were a recurring defect in earlier briefs.
    for label in ("exact", "reformulated", "more_general", "partial"):
        picked.extend(by_label.get(label, []))
    picked.extend(none_pool[:40 - len(picked)])
    picked = picked[:40]
    rng.shuffle(picked)

    concepts = {}
    for cp in ("data/concepts_fields/concepts.jsonl",):
        if (ROOT / cp).exists():
            for c in load_jsonl(cp):
                concepts[c["id"]] = c

    lean_checks = {}
    lc = ROOT / "data/alignment/fields_v3/lean_checks.jsonl"
    if lc.exists():
        for r in load_jsonl("data/alignment/fields_v3/lean_checks.jsonl"):
            lean_checks[r["concept_id"]] = r

    lines = [
        "# Alignment review sample — fields / linear algebra v3 (Brief 8)",
        "",
        f"alignment-sha256: {sha}",
        f"seed: {SEED}",
        "",
        "40 alignments drawn by seeded random from the FINAL fields_v3 alignment,",
        "stratified across labels, EXCLUDING the items of the first two fields samples.",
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
            lines.append("> " + concept["statement"][:600].replace("\n", " "))
            lines.append("")
        for rz in (r.get("mathlib_realizations") or [])[:2]:
            lines.append(f"mathlib `{rz['node_id']}` ({rz.get('role', '?')})")
            lines.append("")
        lc_row = lean_checks.get(r["judson_concept_id"])
        lines.append(f"lean_verified: {lc_row['status'] if lc_row else r.get('lean_verified', 'not_applicable')}")
        lines.append("")
        lines.append(f"Justification: {r.get('justification', '')[:300]}")
        lines.append("")
        lines.append("verdict: ")
        lines.append("note: ")
        lines.append("")

    out = ROOT / "review/alignment_sample_fields_v3.md"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"wrote {out}: {len(picked)} items, {len(excluded)} exclusions honoured")
    overlap = {r["judson_concept_id"] for r in picked} & excluded
    assert not overlap, f"overlap with prior samples: {overlap}"


if __name__ == "__main__":
    main()
