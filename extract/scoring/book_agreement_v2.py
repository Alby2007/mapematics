"""E2 replication analysis v2 (Brief 6 A1 rerun + A4 nulls).

Differences from v1:
- reads the v2 canonical layer (like-with-like matches, no inheritance)
- every confirmation rate is reported at hop 1 and hop <= 3, each with a
  null model: degree-preserving rewired edge sets over the same canonical
  universe, 200 iterations, reporting the mean null confirmation rate
- output follows the brief6 convention: every rate has a null_rate sibling

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.scoring.book_agreement_v2
"""

from __future__ import annotations

import json
import random
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20240502
SCHEMA = "brief6"


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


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


def reachable(adj, src, dst, max_hops):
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


def confirm_rate(edge_pairs, madj, hops):
    total = len(edge_pairs)
    hits = sum(1 for a, b in edge_pairs if reachable(madj, a, b, hops))
    return hits, total, (hits / total if total else 0.0)


def main() -> int:
    canonical = load_jsonl(ROOT / "data/concepts_canonical_v2/canonical_concepts.jsonl")
    both = [c for c in canonical if c["in_both_books"]]
    both_ids = {c["canonical_id"] for c in both}
    print(f"canonical concepts in both books (v2): {len(both)}")

    judson_concepts = {}
    for path in ("data/concepts/judson_concepts.jsonl", "data/concepts_rings/judson_concepts.jsonl"):
        p = ROOT / path
        if p.exists():
            for c in load_jsonl(p):
                judson_concepts[c["id"]] = c
    ernst_concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_ernst/ernst_concepts.jsonl")}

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

    judson_edges = []
    for path in ("data/judson/edges.v2.jsonl", "data/judson_rings/edges.ring_scoring.jsonl"):
        p = ROOT / path
        if p.exists():
            judson_edges.extend(load_jsonl(p))
    ernst_edges = load_jsonl(ROOT / "data/ernst_parsed/edges.jsonl")

    jadj = lift_to_canonical(judson_edges, judson_nodes_index)
    eadj = lift_to_canonical(ernst_edges, ernst_nodes_index)

    def pairs(adj):
        return {(a, b) for a, outs in adj.items() for b in outs}

    jpairs = pairs(jadj)
    epairs = pairs(eadj)
    consensus = jpairs & epairs
    print(f"canonical statement edges — judson: {len(jpairs)}, ernst: {len(epairs)}, consensus: {len(consensus)}")

    # ---- null model for agreement (same as v1) ----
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

    # ---- mathlib canonical adjacency ----
    mathlib_edges = load_jsonl(ROOT / "data/mathlib_rings3/edges.jsonl")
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

    # ---- confirmation with nulls, hop 1 and hop <= 3 ----
    # null: rewire each edge set's edges over the canonical universe preserving
    # out-degree per source concept, measure confirmation rate, repeat.
    def null_rates(edge_pairs, hops, iterations=200):
        outdeg = defaultdict(int)
        for a, b in edge_pairs:
            outdeg[a] += 1
        rates = []
        for _ in range(iterations):
            rewired = set()
            for a, deg in outdeg.items():
                for b in rng.sample(universe, min(deg + 1, len(universe))):
                    if a != b:
                        rewired.add((a, b))
                    if len([x for x in rewired if x[0] == a]) >= deg:
                        break
            _, t, r = confirm_rate(rewired, madj, hops)
            rates.append(r)
        return sum(rates) / len(rates) if rates else 0.0, max(rates) if rates else 0.0

    groups = {
        "consensus": consensus,
        "judson_only": jpairs - epairs,
        "ernst_only": epairs - jpairs,
    }
    confirmation = {}
    for name, pairset in groups.items():
        entry = {}
        for hops, key in ((1, "hop1"), (3, "hop_le3")):
            hits, total, rate = confirm_rate(sorted(pairset), madj, hops)
            nmean, nmax = null_rates(sorted(pairset), hops)
            entry[key] = {
                "hits": hits, "total": total,
                "rate": round(rate, 4),
                "null_rate": round(nmean, 4),
                "null_max": round(nmax, 4),
            }
            print(f"  {name} {key}: {hits}/{total} = {rate:.3f} vs null {nmean:.3f} (max {nmax:.3f})")
        confirmation[name] = entry

    out = {
        "schema": SCHEMA,
        "canonical_in_both": len(both),
        "judson_canonical_edges": len(jpairs),
        "ernst_canonical_edges": len(epairs),
        "consensus_edges": len(consensus),
        "null_overlap_mean": round(null_mean, 2),
        "null_overlap_max": null_max,
        "judson_share_reproduced": round(len(consensus) / len(jpairs), 4) if jpairs else 0,
        "ernst_share_reproduced": round(len(consensus) / len(epairs), 4) if epairs else 0,
        "confirmation": confirmation,
    }
    outdir = ROOT / "data/scores/book_agreement_v2"
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "summary.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {outdir / 'summary.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
