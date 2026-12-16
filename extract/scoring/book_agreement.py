"""E2 replication analysis: do the two books agree with each other?

Part 1 — for canonical concepts present in both books, how often does a
statement dependency in one book appear in the other, against a degree-
preserving null model.

Part 2 — split canonical edges into consensus (both books) vs single-book
edges and compare their mathlib confirmation rates.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.scoring.book_agreement
"""

from __future__ import annotations

import json
import random
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20240502


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def canonical_index(canonical):
    """node id -> canonical id per source, plus mathlib node -> canonical ids."""
    by_source = {"judson": defaultdict(set), "ernst": defaultdict(set), "mathlib": defaultdict(set)}
    for c in canonical:
        for r in c["realizations"]:
            if r["source"] in ("judson", "ernst"):
                # realization is a concept id: expand to the concept's node realizations
                by_source[r["source"]][r["concept_id"]].add(c["canonical_id"])
            elif r["source"] == "mathlib":
                for nid in r["node_ids"]:
                    by_source["mathlib"][nid].add(c["canonical_id"])
    return by_source


def lift_to_canonical(edges, node_to_canonical):
    lifted = defaultdict(set)
    for e in edges:
        if e["relation"] != "statement_uses":
            continue
        srcs = node_to_canonical.get(e["src"], set())
        dsts = node_to_canonical.get(e["dst"], set())
        for a in srcs:
            for b in dsts:
                if a != b:
                    lifted[a].add(b)
    return lifted


def main() -> int:
    canonical = load_jsonl(ROOT / "data/concepts_canonical/canonical_concepts.jsonl")
    both = [c for c in canonical if c["in_both_books"]]
    both_ids = {c["canonical_id"] for c in both}
    print(f"canonical concepts in both books: {len(both)}")

    # expand concept ids in canonical realizations to node ids for lifting
    judson_concepts = {}
    for path in ("data/concepts/judson_concepts.jsonl", "data/concepts_rings/judson_concepts.jsonl"):
        p = ROOT / path
        if p.exists():
            for c in load_jsonl(p):
                judson_concepts[c["id"]] = c
    ernst_concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_ernst/ernst_concepts.jsonl")}

    # canonical membership per source-node
    def expand_node_index(source):
        node_index = defaultdict(set)
        for c in canonical:
            if c["canonical_id"] not in both_ids:
                continue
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

    judson_nodes_index = expand_node_index("judson")
    ernst_nodes_index = expand_node_index("ernst")

    # load edges — judson group v2 + ring edges, ernst edges
    judson_edges = []
    for path in ("data/judson/edges.v2.jsonl", "data/judson_rings/edges.ring_scoring.jsonl"):
        p = ROOT / path
        if p.exists():
            judson_edges.extend(load_jsonl(p))
    ernst_edges = load_jsonl(ROOT / "data/ernst_parsed/edges.jsonl")
    print(f"judson node edges: {len(judson_edges)}, ernst: {len(ernst_edges)}")

    jadj = lift_to_canonical(judson_edges, judson_nodes_index)
    eadj = lift_to_canonical(ernst_edges, ernst_nodes_index)

    def pairs(adj):
        return {(a, b) for a, outs in adj.items() for b in outs}

    jpairs = pairs(jadj)
    epairs = pairs(eadj)
    consensus = jpairs & epairs
    print(f"canonical statement edges — judson: {len(jpairs)}, ernst: {len(epairs)}, consensus: {len(consensus)}")

    # ---- null model for agreement ----
    # randomly rewire the ernst edge set over the same canonical concept universe,
    # preserving each source's out-degree; measure overlap with judson edges.
    rng = random.Random(SEED)
    universe = sorted(both_ids)
    n_iter = 200
    null_overlaps = []
    ernst_outdeg = {a: len(outs) for a, outs in eadj.items()}
    targets_pool = [b for outs in eadj.values() for b in outs]
    for _ in range(n_iter):
        rewired = set()
        for a, deg in ernst_outdeg.items():
            tgts = rng.sample(targets_pool, min(deg, len(targets_pool)))
            for b in tgts:
                if a != b:
                    rewired.add((a, b))
        null_overlaps.append(len(rewired & jpairs))
    null_mean = sum(null_overlaps) / len(null_overlaps)
    null_max = max(null_overlaps)
    print(f"agreement: real overlap {len(consensus)} vs null mean {null_mean:.1f} (max {null_max})")
    jrate = len(consensus) / len(jpairs) if jpairs else 0
    erate = len(consensus) / len(epairs) if epairs else 0
    print(f"share of judson edges reproduced in ernst: {jrate:.3f}; share of ernst in judson: {erate:.3f}")

    # ---- part 2: consensus vs single-book mathlib confirmation ----
    mathlib_edges = load_jsonl(ROOT / "data/mathlib_rings3/edges.jsonl")
    # mathlib canonical adjacency
    m_node_index = defaultdict(set)
    for c in canonical:
        if c["canonical_id"] not in both_ids:
            continue
        for r in c["realizations"]:
            if r["source"] == "mathlib":
                for nid in r["node_ids"]:
                    m_node_index[nid].add(c["canonical_id"])
    madj = defaultdict(set)
    for e in mathlib_edges:
        for a in m_node_index.get(e["src"], ()):
            for b in m_node_index.get(e["dst"], ()):
                if a != b:
                    madj[a].add(b)

    def reachable(adj, src, dst, max_hops=3):
        if src == dst:
            return True
        frontier = {src}
        seen = set(frontier)
        for _ in range(max_hops):
            new = set()
            for x in frontier:
                for y in adj.get(x, ()):
                    if y == dst:
                        return True
                    if y not in seen:
                        seen.add(y)
                        new.add(y)
            frontier = new
            if not frontier:
                return False
        return False

    def confirm_rate(edge_pairs):
        total = 0
        hits = 0
        for a, b in sorted(edge_pairs):
            total += 1
            if reachable(madj, a, b, 3):
                hits += 1
        return hits, total, (hits / total if total else 0)

    ch, ct, crate = confirm_rate(consensus)
    jonly = jpairs - epairs
    eonly = epairs - jpairs
    jh, jt, jrate2 = confirm_rate(jonly)
    eh, et, erate2 = confirm_rate(eonly)
    print(f"mathlib confirmation within 3 hops:")
    print(f"  consensus edges: {ch}/{ct} = {crate:.3f}")
    print(f"  judson-only edges: {jh}/{jt} = {jrate2:.3f}")
    print(f"  ernst-only edges: {eh}/{et} = {erate2:.3f}")

    out = {
        "canonical_in_both": len(both),
        "judson_canonical_edges": len(jpairs),
        "ernst_canonical_edges": len(epairs),
        "consensus_edges": len(consensus),
        "null_overlap_mean": round(null_mean, 2),
        "null_overlap_max": null_max,
        "judson_share_reproduced": round(jrate, 4),
        "ernst_share_reproduced": round(erate, 4),
        "confirmation": {
            "consensus": {"hits": ch, "total": ct, "rate": round(crate, 4)},
            "judson_only": {"hits": jh, "total": jt, "rate": round(jrate2, 4)},
            "ernst_only": {"hits": eh, "total": et, "rate": round(erate2, 4)},
        },
    }
    outdir = ROOT / "data/scores/book_agreement"
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "summary.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {outdir / 'summary.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
