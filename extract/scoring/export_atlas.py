"""Export the atlas dataset — four disciplines, three bridge types (Brief 6 Part D).

viewer/data/atlas.json:
  nodes: concepts participating in at least one cross-discipline link, each
         with discipline, kind, name, short statement, alignment label
  links: cross-discipline links of three types, drawn differently:
         - dependency: judson concept statement-edges crossing disciplines,
           with mathlib confirmation status as evidence
         - analogy: top entries of the four-discipline combined analogy
           ranking (when data/bridges/fields_analogy/combined.jsonl exists)
         - correspondence: entries of the combined correspondence ranking
           whose disciplines differ

  each link carries its evidence: statements, detector scores, mathlib
  realizations, which signals/sources support it.

Usage: python -m extract.scoring.export_atlas [--top-analogies 60] [--top-correspondences 40]
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path

from extract.scoring.lift import build_concept_index, lift_edges, load_jsonl, reachable_within

ROOT = Path(__file__).resolve().parents[2]
DISCIPLINES = ["group_theory", "ring_theory", "field_theory", "linear_algebra"]


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--top-analogies", type=int, default=60)
    parser.add_argument("--top-correspondences", type=int, default=40)
    parser.add_argument("--out", type=Path, default=ROOT / "viewer/data/atlas.json")
    args = parser.parse_args(argv)

    concepts = load_jsonl(ROOT / "data/concepts_fields/concepts.jsonl")
    cmap = {c["id"]: c for c in concepts}
    judson_edges = load_jsonl(ROOT / "data/judson_fields/edges.jsonl")
    judson_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/judson_fields/nodes.jsonl")}
    ml_edges = load_jsonl(ROOT / "data/mathlib_fields1/edges.jsonl")
    alignment = {r["judson_concept_id"]: r for r in load_jsonl(ROOT / "data/alignment/fields_v1/alignment_union.jsonl")}

    def short_statement(cid):
        for r in cmap.get(cid, {}).get("realizations", []):
            if r.get("source") == "judson" and r.get("role") == "defines":
                return ((judson_nodes.get(r["node_id"]) or {}).get("statement") or "")[:400]
        return ""

    def mathlib_reals(cid):
        row = alignment.get(cid) or {}
        return [x["node_id"] for x in row.get("mathlib_realizations", [])]

    index = build_concept_index(concepts)
    lifted = lift_edges(judson_edges, index, "judson")
    ml_lifted = lift_edges(ml_edges, index, "mathlib")
    adj = defaultdict(set)
    for (s, d, rel) in ml_lifted:
        adj[s].add(d)

    links = []

    # ---- dependencies: cross-discipline concept edges, both relations ----
    # field theory depends on linear algebra mostly in proofs (degree language
    # in statements); both relations are genuine dependencies — the evidence
    # records which.
    dep_relations = defaultdict(set)
    for (src, dst, rel) in sorted(lifted):
        d1 = cmap.get(src, {}).get("discipline")
        d2 = cmap.get(dst, {}).get("discipline")
        if not (d1 and d2 and d1 != d2 and d1 in DISCIPLINES and d2 in DISCIPLINES):
            continue
        dep_relations[(src, dst)].add(rel)
    for (src, dst), rels in sorted(dep_relations.items()):
        d1 = cmap[src]["discipline"]
        d2 = cmap[dst]["discipline"]
        confirmed = reachable_within(adj, src, dst, 3)
        links.append({
            "src": src, "dst": dst, "type": "dependency",
            "disciplines": sorted({d1, d2}),
            "evidence": {
                "kind": "dependency",
                "relations": sorted(rels),
                "judson_statement_edge": "statement_uses" in rels,
                "mathlib_confirmed_within_3_hops": bool(confirmed),
                "src_statement": short_statement(src),
                "dst_statement": short_statement(dst),
                "src_mathlib": mathlib_reals(src),
                "dst_mathlib": mathlib_reals(dst),
                "support": "judson" + ("+mathlib" if confirmed else " only"),
            },
        })

    # ---- analogies ----
    # A5 outcome for the four-discipline run: neither detector joined the
    # combined ranking (zero top-100 overlap), so there is no combined ranking
    # to draw. The atlas shows the statement detector's top pairs, labelled
    # as single-detector evidence in the link data.
    analogy_path = ROOT / "data/bridges/fields_analogy/combined.jsonl"
    stmt_path = ROOT / "data/bridges/fields_analogy/statement.jsonl"
    rows = []
    combined_empty = True
    if analogy_path.exists():
        rows = load_jsonl(analogy_path)
        combined_empty = len(rows) == 0
    if rows:
        for row in rows[: args.top_analogies]:
            a, b = row["pair"]
            if a not in cmap or b not in cmap:
                continue
            links.append({
                "src": a, "dst": b, "type": "analogy",
                "disciplines": sorted(row.get("disciplines", [])),
                "evidence": {
                    "kind": "analogy",
                    "ranking": "combined (A5-included detectors)",
                    "combined_score": row.get("combined_score"),
                    "detector_scores": row.get("detector_scores"),
                    "src_statement": short_statement(a),
                    "dst_statement": short_statement(b),
                    "src_mathlib": mathlib_reals(a),
                    "dst_mathlib": mathlib_reals(b),
                    "support": "detectors: " + ", ".join(sorted((row.get("detector_scores") or {}).keys())),
                },
            })
    elif combined_empty and stmt_path.exists():
        # dedupe mirrored pairs, skip within-discipline noise by construction
        seen_pairs = set()
        n_added = 0
        for row in load_jsonl(stmt_path):
            if n_added >= args.top_analogies:
                break
            a, b = row["pair"]
            if a not in cmap or b not in cmap:
                continue
            key = tuple(sorted((a, b)))
            if key in seen_pairs:
                continue
            seen_pairs.add(key)
            n_added += 1
            links.append({
                "src": a, "dst": b, "type": "analogy",
                "disciplines": sorted(row.get("disciplines", [])),
                "evidence": {
                    "kind": "analogy",
                    "ranking": "statement detector only — the combined ranking is empty because no detector pair overlapped beyond chance (A5)",
                    "combined_score": None,
                    "detector_scores": {"statement": row.get("score")},
                    "src_statement": short_statement(a),
                    "dst_statement": short_statement(b),
                    "src_mathlib": mathlib_reals(a),
                    "dst_mathlib": mathlib_reals(b),
                    "support": "statement detector (single-detector; not A5-combined)",
                },
            })

    # ---- correspondences ----
    # concept-keyed entries render as self-loop bridges on the concept;
    # mathlib-keyed entries (no aligned concept) go into a side list the
    # viewer renders separately — they cannot anchor to the textbook map.
    corr_path = ROOT / "data/bridges/correspondences_combined.jsonl"
    mathlib_only_correspondences = []
    if corr_path.exists():
        rows = load_jsonl(corr_path)
        concept_rows = [r for r in rows if r["key_kind"] == "concept" and r["key"] in cmap and len(set(r.get("disciplines", []))) >= 2]
        mathlib_rows = [r for r in rows if not (r["key_kind"] == "concept" and r["key"] in cmap) and len(set(r.get("disciplines", []))) >= 2]
        for row in concept_rows[: args.top_correspondences]:
            links.append({
                "src": row["key"],
                "dst": row["key"],
                "type": "correspondence",
                "self_link": True,
                "disciplines": sorted(set(row.get("disciplines", []))),
                "evidence": {
                    "kind": "correspondence",
                    "score": row.get("score"),
                    "forms": row.get("forms"),
                    "in_textbook_signal": row.get("in_textbook_signal"),
                    "in_mathlib_signal": row.get("in_mathlib_signal"),
                    "mathlib_nodes": row.get("mathlib_nodes"),
                    "textbook_statement": row.get("textbook_statement"),
                    "mathlib_statement": row.get("mathlib_statement"),
                    "support": ("textbook" if row.get("in_textbook_signal") else "")
                               + ("+mathlib" if row.get("in_mathlib_signal") else ""),
                },
            })
        for row in mathlib_rows[: args.top_correspondences]:
            mathlib_only_correspondences.append({
                "key": row["key"],
                "score": row.get("score"),
                "disciplines": sorted(set(row.get("disciplines", []))),
                "forms": row.get("forms"),
                "statement": row.get("mathlib_statement"),
                "kind": (row.get("mathlib") or [{}])[0].get("kind") if row.get("mathlib") else None,
            })

    # ---- nodes: participants only ----
    participants = set()
    for l in links:
        for end in (l["src"], l["dst"]):
            if end in cmap:
                participants.add(end)
    nodes = []
    for cid in sorted(participants):
        c = cmap[cid]
        row = alignment.get(cid) or {}
        nodes.append({
            "id": cid,
            "name": c.get("name"),
            "kind": c.get("kind"),
            "discipline": c.get("discipline"),
            "disciplines_all": c.get("disciplines_all"),
            "statement": short_statement(cid),
            "alignment_label": row.get("label"),
            "mathlib": mathlib_reals(cid)[:4],
        })
    links = [l for l in links if l["src"] in participants and (l["dst"] in participants or l.get("self_link"))]

    args.out.parent.mkdir(parents=True, exist_ok=True)
    # ---- predictions (Brief 7 Part D): fourth link type, dotted, coloured
    # by outcome. Structural holes anchor to their concept pair; transfer and
    # unification predictions anchor to the dictionary-pair concepts.
    outcomes = {}
    for ofile in ("data/predictions/outcomes_frozen_v1.jsonl",):
        op = ROOT / ofile
        if op.exists():
            for line in open(op, encoding="utf-8"):
                o = json.loads(line)
                outcomes[o["prediction_id"]] = o
    frozen_path = ROOT / "data/predictions/frozen_v1.jsonl"
    if frozen_path.exists():
        for line in open(frozen_path, encoding="utf-8"):
            row = json.loads(line)
            pair = None
            if row["generator"] == "structural":
                pair = (row.get("concept_a"), row.get("concept_b"))
            elif row.get("dictionary_pair"):
                pair = tuple(row["dictionary_pair"])
            if not pair or not all(p in cmap for p in pair if p):
                continue
            a, b = pair
            oc = outcomes.get(row["prediction_id"], {})
            links.append({
                "src": a, "dst": b, "type": "prediction",
                "disciplines": sorted(row.get("disciplines", [])),
                "outcome": oc.get("outcome", "untested"),
                "evidence": {
                    "kind": "prediction",
                    "prediction_id": row["prediction_id"],
                    "generator": row["generator"],
                    "nl_statement": row.get("nl_statement"),
                    "outcome": oc.get("outcome", "untested"),
                    "lemma": oc.get("lemma"),
                    "score": row.get("score"),
                },
            })

    payload = {
        "nodes": nodes,
        "links": links,
        "disciplines": DISCIPLINES,
        "mathlib_only_correspondences": mathlib_only_correspondences,
        "stats": {
            "nodes": len(nodes),
            "dependencies": sum(1 for l in links if l["type"] == "dependency"),
            "analogies": sum(1 for l in links if l["type"] == "analogy"),
            "correspondences": sum(1 for l in links if l["type"] == "correspondence"),
        },
    }
    args.out.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(payload["stats"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
