"""Export the lifted concept graph as a third viewer dataset.

Output: viewer/data/concepts.json in the compact viewer format, extended:
  nodes: [id, kind, name, description, group, tier, flags, chapter,
          realizations, alignment_label, alignment_confidence, alignment_justification]
  edges: [src_index, dst_index, relation_code, agreement_code, confidence, evidence]
    agreement_code indexes PROVENANCE = ["both", "judson", "mathlib"]

Usage: .venv/Scripts/python -m extract.scoring.export_concepts
"""

from __future__ import annotations

import json
from pathlib import Path

from .lift import build_concept_index, lift_edges, load_jsonl

ROOT = Path(__file__).resolve().parents[2]
RELATIONS = ["statement_uses", "proof_uses"]


def main() -> int:
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--concepts", type=Path, default=ROOT / "data/concepts/concepts.jsonl")
    parser.add_argument("--alignment", type=Path, default=ROOT / "data/alignment/alignment.jsonl")
    parser.add_argument("--out", type=Path, default=ROOT / "viewer/data/concepts.json")
    parser.add_argument("--source-name", default="concepts")
    parser.add_argument("--judson-nodes", type=Path, default=ROOT / "data/judson/nodes.jsonl")
    parser.add_argument("--judson-edges", type=Path, default=ROOT / "data/judson/edges.v2.jsonl")
    parser.add_argument("--mathlib-nodes", type=Path, default=ROOT / "data/mathlib/nodes.jsonl")
    parser.add_argument("--mathlib-edges", type=Path, default=ROOT / "data/mathlib/edges.jsonl")
    parser.add_argument("--source", default="judson", help="textbook source key (judson or ernst)")
    args = parser.parse_args()
    provenances = ["both", args.source, "mathlib"]
    concepts = load_jsonl(args.concepts)
    index = build_concept_index(concepts)
    alignment = {
        row["judson_concept_id"]: row
        for row in load_jsonl(args.alignment)
    }
    judson_nodes = {n["id"]: n for n in load_jsonl(args.judson_nodes)}
    mathlib_nodes = {n["id"]: n for n in load_jsonl(args.mathlib_nodes)}

    judson_edges = load_jsonl(args.judson_edges)
    mathlib_edges = load_jsonl(args.mathlib_edges)
    lifted_j = lift_edges(judson_edges, index, args.source)
    lifted_m = lift_edges(mathlib_edges, index, "mathlib")

    # merge edge sets per (src, dst, relation): agreement status
    pairs = {}
    for (s, d, rel) in sorted(lifted_j):
        pairs.setdefault((s, d, rel), set()).add(args.source)
    for (s, d, rel) in sorted(lifted_m):
        pairs.setdefault((s, d, rel), set()).add("mathlib")

    concept_pos = {c["id"]: i for i, c in enumerate(concepts)}

    node_rows = []
    for c in concepts:
        al = alignment.get(c["id"], {})
        realizations = []
        for r in c["realizations"]:
            node = judson_nodes.get(r["node_id"]) if r["source"] == args.source else mathlib_nodes.get(r["node_id"])
            realizations.append({
                "source": r["source"],
                "node_id": r["node_id"],
                "role": r["role"],
                "name": (node or {}).get("name") or r["node_id"],
                "statement": ((node or {}).get("statement") or "")[:600],
            })
        judson_chapters = [
            (judson_nodes[r["node_id"]].get("location") or {}).get("chapter", "")
            for r in c["realizations"]
            if r["source"] == args.source and r["node_id"] in judson_nodes
        ]
        chapter = judson_chapters[0] if judson_chapters else "(mathlib only)"
        sources = sorted({r["source"] for r in c["realizations"]})
        node_rows.append([
            c["id"], c["kind"], c.get("name") or c["id"], c.get("description") or "",
            chapter,  # group slot: chapter or mathlib-only
            al.get("label") or "",  # tier slot: alignment label
            sources,  # flags slot: which sides realize it
            chapter,
            realizations,
            al.get("label") or "",
            al.get("confidence"),
            al.get("justification") or "",
            al.get("lean_verified") or "",
            (al.get("mathlib_realizations") or [{}])[0].get("node_id", "") if al.get("lean_verified") == "verified" else "",
        ])

    edge_rows = []
    for (s, d, rel) in sorted(pairs):
        sides = pairs[(s, d, rel)]
        agreement = "both" if len(sides) == 2 else next(iter(sides))
        edge_rows.append([
            concept_pos[s], concept_pos[d],
            RELATIONS.index(rel), provenances.index(agreement), 1.0, "",
        ])

    out = {
        "source": args.source_name,
        "relations": RELATIONS,
        "provenances": provenances,
        "nodes": node_rows,
        "edges": edge_rows,
    }
    out_path = args.out
    out_path.write_text(json.dumps(out, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    size_kb = out_path.stat().st_size // 1024
    print(f"concepts export: {len(node_rows)} nodes, {len(edge_rows)} edges, {size_kb} KB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
