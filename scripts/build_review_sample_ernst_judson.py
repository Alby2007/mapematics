"""Build review/alignment_sample_ernst_judson.md — the book-to-book sample (Brief 5 Part D).

30 book-to-book matches, stratified across labels, hash-pinned to the frozen
ernst_judson alignment. Verdicts blank. Generated last.
"""

from __future__ import annotations

import hashlib
import json
import random
from collections import defaultdict
from pathlib import Path

SEED = 20250615
ALIGNMENT = Path("data/alignment/ernst_judson.jsonl")
OUT = Path("review/alignment_sample_ernst_judson.md")


def load_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def alignment_hash() -> str:
    return hashlib.sha256(ALIGNMENT.read_bytes()).hexdigest()


def main() -> int:
    import sys as _sys
    out_path = Path(_sys.argv[1]) if len(_sys.argv) > 1 else OUT
    rows = load_jsonl(ALIGNMENT)
    ernst_concepts = {c["id"]: c for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}
    ernst_nodes = {n["id"]: n for n in load_jsonl("data/ernst_parsed/nodes.jsonl")}
    judson_concepts = {}
    for path in ("data/concepts/judson_concepts.jsonl", "data/concepts_rings/judson_concepts.jsonl"):
        for c in load_jsonl(path):
            judson_concepts[c["id"]] = c
    judson_nodes = {n["id"]: n for n in load_jsonl("data/judson_rings/nodes.jsonl")}
    # group-chapter nodes live in the group-scope node file
    for n in load_jsonl("data/judson/nodes.jsonl"):
        judson_nodes.setdefault(n["id"], n)

    # only matched rows are reviewable; stratify by label
    matched = [r for r in rows if r["judson_concept_id"] != "none"]
    strata: dict[str, list] = defaultdict(list)
    for r in matched:
        strata[r["label"]].append(r)

    rng = random.Random(SEED)
    total = len(matched)
    quotas = {label: max(2, round(30 * len(rs) / total)) for label, rs in strata.items()}
    chosen = []
    for label in sorted(strata):
        pool = sorted(strata[label], key=lambda r: r["ernst_concept_id"])
        rng.shuffle(pool)
        chosen.extend(pool[: quotas[label]])
    seen = set()
    final = []
    for r in chosen:
        if r["ernst_concept_id"] not in seen:
            seen.add(r["ernst_concept_id"])
            final.append(r)
    if len(final) < 30:
        rest = [r for r in matched if r["ernst_concept_id"] not in seen]
        rng.shuffle(rest)
        for r in rest:
            if len(final) >= 30:
                break
            final.append(r)
    final = final[:30]
    final.sort(key=lambda r: (r["label"], r["ernst_concept_id"]))

    digest = alignment_hash()
    lines = [
        "# Alignment review sample — Ernst to Judson, book-to-book (Brief 5)",
        "",
        f"alignment-sha256: {digest}",
        f"seed: {SEED}",
        "",
        "30 book-to-book matches drawn by seeded random from the FINAL Ernst-Judson alignment,",
        "stratified across labels. Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.",
        "",
    ]
    for index, r in enumerate(final, 1):
        ecid, jcid = r["ernst_concept_id"], r["judson_concept_id"]
        econcept = ernst_concepts.get(ecid, {})
        edef = next((x for x in econcept.get("realizations", []) if x["role"] == "defines"), (econcept.get("realizations") or [{}])[0])
        enode = ernst_nodes.get(edef.get("node_id", ""), {})
        estmt = " ".join((enode.get("statement") or "").split())[:400]
        jconcept = judson_concepts.get(jcid, {})
        jdef = next((x for x in jconcept.get("realizations", []) if x["role"] == "defines" and x["source"] == "judson"), (jconcept.get("realizations") or [{}])[0])
        jnode = judson_nodes.get(jdef.get("node_id", ""), {})
        jstmt = " ".join((jnode.get("statement") or "").split())[:400]
        lines.append(f"## {index}. `{ecid}` ↔ `{jcid}` — proposed: **{r['label']}** (confidence {r['confidence']})")
        lines.append("")
        lines.append(f"Ernst ({econcept.get('name') or ecid}):")
        lines.append("")
        lines.append(f"> {estmt}")
        lines.append("")
        lines.append(f"Judson ({jconcept.get('name') or jcid}):")
        lines.append("")
        lines.append(f"> {jstmt}")
        lines.append("")
        lines.append(f"Note: {r['note']}")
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
