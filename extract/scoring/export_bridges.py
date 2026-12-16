"""Export the combined two-discipline dataset for the viewer (Brief 4).

Produces viewer/data/concepts_combined.json:
- group-theory concepts and ring-theory concepts in one graph, discipline-tagged
- within-discipline dependency edges (from each discipline's judson edge set)
- cross-discipline dependency edges highlighted (edge kind 'cross')
- the top-N combined-ranking analogy pairs as dashed 'analogy' links
  (a separate edge kind so the viewer can toggle them)

Node rows extend the concepts format with a discipline slot; edge rows with a
kind slot ('dep' dependency or 'analogy') plus cross flag.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.scoring.export_bridges [--top-n 30]
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from .lift import build_concept_index, lift_edges, load_jsonl

ROOT = Path(__file__).resolve().parents[2]

RELATIONS = ["statement_uses", "proof_uses"]
PROVENANCE = ["judson", "mathlib", "both"]
RING_CHAPTERS = ("rings", "poly", "domains")


def chapter_of_node(nid: str) -> str:
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--top-n", type=int, default=30)
    args = parser.parse_args()

    concepts = load_jsonl(ROOT / "data/concepts_rings/concepts.union.jsonl")
    index = build_concept_index(concepts)
    group_alignment = {r["judson_concept_id"]: r for r in load_jsonl(ROOT / "data/alignment/v3.1/alignment.jsonl")}
    ring_alignment = {r["judson_concept_id"]: r for r in load_jsonl(ROOT / "data/alignment/rings_v1.1/alignment.jsonl")}
    alignment = dict(group_alignment)
    alignment.update(ring_alignment)

    judson_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/judson_rings/nodes.jsonl")}
    mathlib_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib_rings3/nodes.jsonl")}

    # discipline per concept from defining judson realization
    discipline = {}
    for c in concepts:
        chapters = set()
        for r in c.get("realizations", []):
            if r["source"] == "judson" and r["role"] == "defines":
                chapters.add(chapter_of_node(r["node_id"]))
        if any(ch in RING_CHAPTERS for ch in chapters):
            discipline[c["id"]] = "ring"
        elif chapters:
            discipline[c["id"]] = "group"
        else:
            discipline[c["id"]] = "mathlib-only"

    judson_edges = load_jsonl(ROOT / "data/judson_rings/edges.jsonl")
    mathlib_edges = load_jsonl(ROOT / "data/mathlib_rings3/edges.jsonl")
    lifted_j = lift_edges(judson_edges, index, "judson")
    lifted_m = lift_edges(mathlib_edges, index, "mathlib")

    pairs = {}
    for (s, d, rel) in sorted(lifted_j):
        pairs.setdefault((s, d, rel), set()).add("judson")
    for (s, d, rel) in sorted(lifted_m):
        pairs.setdefault((s, d, rel), set()).add("mathlib")

    concept_pos = {c["id"]: i for i, c in enumerate(concepts)}

    node_rows = []
    for c in concepts:
        al = alignment.get(c["id"], {})
        realizations = []
        for r in c["realizations"][:8]:
            node = judson_nodes.get(r["node_id"]) if r["source"] == "judson" else mathlib_nodes.get(r["node_id"])
            realizations.append({
                "source": r["source"],
                "node_id": r["node_id"],
                "role": r["role"],
                "name": (node or {}).get("name") or r["node_id"],
                "statement": ((node or {}).get("statement") or "")[:400],
            })
        judson_chapters = [
            chapter_of_node(r["node_id"])
            for r in c["realizations"]
            if r["source"] == "judson"
        ]
        chapter = judson_chapters[0] if judson_chapters else "(mathlib only)"
        node_rows.append([
            c["id"], c["kind"], c.get("name") or c["id"], c.get("description") or "",
            chapter,
            al.get("label") or "",
            sorted({r["source"] for r in c["realizations"]}),
            chapter,
            realizations,
            al.get("label") or "",
            al.get("confidence"),
            al.get("justification") or "",
            al.get("lean_verified") or "",
            "",
            discipline[c["id"]],
        ])

    edge_rows = []
    for (s, d, rel) in sorted(pairs):
        sides = pairs[(s, d, rel)]
        agreement = "both" if len(sides) == 2 else next(iter(sides))
        cross = discipline.get(s) != discipline.get(d) and "mathlib-only" not in (discipline.get(s), discipline.get(d))
        edge_rows.append([
            concept_pos[s], concept_pos[d],
            RELATIONS.index(rel), PROVENANCE.index(agreement), 1.0,
            "cross" if cross else "", "dep",
        ])

    # analogy links: top-N combined pairs where both concepts exist in the export
    analogies = []
    analog_path = ROOT / "data/bridges/analogies_combined.jsonl"
    if analog_path.exists():
        for line in open(analog_path, encoding="utf-8"):
            if len(analogies) >= args.top_n:
                break
            if line.strip():
                analogies.append(json.loads(line))
    n_analogy_edges = 0
    for a in analogies:
        g, r = a["group_concept"], a["ring_concept"]
        if g in concept_pos and r in concept_pos:
            edge_rows.append([
                concept_pos[g], concept_pos[r],
                0, 0, round(float(a["score"]), 3),
                "analogy", "analogy",
            ])
            n_analogy_edges += 1

    out = {
        "source": "concepts_combined",
        "relations": RELATIONS,
        "provenances": PROVENANCE,
        "disciplines": ["group", "ring", "mathlib-only"],
        "nodes": node_rows,
        "edges": edge_rows,
    }
    out_path = ROOT / "viewer/data/concepts_combined.json"
    out_path.write_text(json.dumps(out, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    size_kb = out_path.stat().st_size // 1024
    print(f"combined export: {len(node_rows)} nodes ({sum(1 for d in discipline.values() if d == 'group')} group, "
          f"{sum(1 for d in discipline.values() if d == 'ring')} ring), "
          f"{len(edge_rows)} edges ({n_analogy_edges} analogy), {size_kb} KB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
