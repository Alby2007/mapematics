"""Export the canonical concept layer for the viewer (Brief 5).

Each node is a canonical concept carrying its judson statement, ernst
statement and mathlib realization side by side. Edges are canonical
statement dependencies coloured by consensus status:
  provenance "both"   = consensus edge (present in both books)
  provenance "judson" = judson-only edge
  provenance "ernst"  = ernst-only edge (palette extended)

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.scoring.export_canonical
"""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path

from .lift import load_jsonl

ROOT = Path(__file__).resolve().parents[2]
RELATIONS = ["statement_uses"]
PROVENANCES = ["both", "judson", "ernst"]


def main() -> int:
    canonical = load_jsonl(ROOT / "data/concepts_canonical/canonical_concepts.jsonl")
    judson_concepts = {}
    for path in ("data/concepts/judson_concepts.jsonl", "data/concepts_rings/judson_concepts.jsonl"):
        for c in load_jsonl(ROOT / path):
            judson_concepts[c["id"]] = c
    ernst_concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_ernst/ernst_concepts.jsonl")}
    judson_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/judson_rings/nodes.jsonl")}
    for n in load_jsonl(ROOT / "data/judson/nodes.jsonl"):
        judson_nodes.setdefault(n["id"], n)
    ernst_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/ernst_parsed/nodes.jsonl")}
    mathlib_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib_rings3/nodes.jsonl")}
    matches = {r["ernst_concept_id"]: r for r in load_jsonl(ROOT / "data/alignment/ernst_judson.jsonl")}

    def book_statement(concept, nodes, source):
        if concept is None:
            return "", ""
        defining = next((r["node_id"] for r in concept.get("realizations", []) if r["source"] == source and r["role"] == "defines"), None)
        if not defining:
            defining = next((r["node_id"] for r in concept.get("realizations", []) if r["source"] == source), None)
        node = nodes.get(defining or "", {})
        return (node.get("statement") or "")[:500], (concept.get("name") or concept.get("id") or "")

    node_rows = []
    canon_pos = {}
    for c in canonical:
        canon_pos[c["canonical_id"]] = len(node_rows)
        judson_c = ernst_c = None
        mathlib_ids = []
        match_label = ""
        for r in c["realizations"]:
            if r["source"] == "judson":
                judson_c = judson_concepts.get(r["concept_id"])
            elif r["source"] == "ernst":
                ernst_c = ernst_concepts.get(r["concept_id"])
                m = matches.get(r["concept_id"])
                if m and m.get("label") != "none":
                    rank = {"exact": 0, "reformulated": 1, "more_general": 2, "more_specific": 2, "partial": 3}
                    if not match_label or rank.get(m["label"], 9) < rank.get(match_label, 9):
                        match_label = m["label"]
            elif r["source"] == "mathlib":
                mathlib_ids.extend(r["node_ids"])
        jstmt, jname = book_statement(judson_c, judson_nodes, "judson")
        estmt, ename = book_statement(ernst_c, ernst_nodes, "ernst")
        mstmt = ""
        mid = ""
        if mathlib_ids:
            mid = mathlib_ids[0]
            mstmt = (mathlib_nodes.get(mid, {}).get("statement") or "")[:300]
        realizations = []
        if judson_c:
            realizations.append({"source": "judson", "concept_id": judson_c["id"], "name": jname, "statement": jstmt})
        if ernst_c:
            realizations.append({"source": "ernst", "concept_id": ernst_c["id"], "name": ename, "statement": estmt})
        for mid2 in mathlib_ids[:3]:
            realizations.append({"source": "mathlib", "node_id": mid2, "name": mid2,
                                 "statement": (mathlib_nodes.get(mid2, {}).get("statement") or "")[:300]})
        name = jname or ename or c["primary"]
        in_both = c["in_both_books"]
        node_rows.append([
            c["canonical_id"], "concept", name, "",
            "both-books" if in_both else "single-book",
            match_label,
            ["judson"] if judson_c and not ernst_c else (["ernst"] if ernst_c and not judson_c else ["judson", "ernst"]),
            "", realizations, match_label, None, "", "", "",
        ])

    # canonical edges per book
    def expand_node_index(source):
        node_index = defaultdict(set)
        for c in canonical:
            for r in c["realizations"]:
                if r["source"] != source:
                    continue
                concept = (judson_concepts if source == "judson" else ernst_concepts).get(r["concept_id"])
                if concept is None:
                    continue
                for rr in concept["realizations"]:
                    if rr["source"] == source:
                        node_index[rr["node_id"]].add(c["canonical_id"])
        return node_index

    jidx = expand_node_index("judson")
    eidx = expand_node_index("ernst")

    def lift(edges, idx):
        lifted = defaultdict(set)
        for e in edges:
            if e["relation"] != "statement_uses":
                continue
            for a in idx.get(e["src"], ()):
                for b in idx.get(e["dst"], ()):
                    if a != b:
                        lifted[a].add(b)
        return {(a, b) for a, outs in lifted.items() for b in outs}

    judson_edges = []
    for path in ("data/judson/edges.v2.jsonl", "data/judson_rings/edges.ring_scoring.jsonl"):
        judson_edges.extend(load_jsonl(ROOT / path))
    ernst_edges = load_jsonl(ROOT / "data/ernst_parsed/edges.jsonl")
    jpairs = lift(judson_edges, jidx)
    epairs = lift(ernst_edges, eidx)
    all_pairs = jpairs | epairs

    edge_rows = []
    for (a, b) in sorted(all_pairs):
        if a not in canon_pos or b not in canon_pos:
            continue
        prov = "both" if (a, b) in jpairs and (a, b) in epairs else ("judson" if (a, b) in jpairs else "ernst")
        edge_rows.append([canon_pos[a], canon_pos[b], 0, PROVENANCES.index(prov), 1.0, ""])

    out = {
        "source": "concepts_canonical",
        "relations": RELATIONS,
        "provenances": PROVENANCES,
        "nodes": node_rows,
        "edges": edge_rows,
    }
    path = ROOT / "viewer/data/concepts_canonical.json"
    path.write_text(json.dumps(out, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    consensus = sum(1 for r in edge_rows if r[3] == 0)
    print(f"canonical export: {len(node_rows)} nodes, {len(edge_rows)} edges ({consensus} consensus), {path.stat().st_size // 1024} KB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
