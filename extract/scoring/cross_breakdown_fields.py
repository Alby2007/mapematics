"""Four-discipline cross-dependency analysis (Brief 6 Part C).

For each ordered discipline pair (D1 -> D2) among group_theory, ring_theory,
field_theory, linear_algebra:

- count: Judson concept statement-edges whose source concept is D1 and target
  concept is D2 (concept disciplines from the defines-realization tagging)
- confirmation: fraction of those edges where the mathlib concept graph
  reaches the target within <= 3 hops, restricted to edges whose endpoints
  are both aligned
- null: same computation with the target replaced by a random aligned concept
  of the same discipline (earlier-in-book than the source where possible,
  matching the scorer's null discipline), fixed seed, mean over trials

Also hop-1 rates and their nulls, per the A4 every-rate-gets-a-null rule.

Usage: python -m extract.scoring.cross_breakdown_fields [--max-hops 3]
"""

from __future__ import annotations

import argparse
import json
import random
from collections import defaultdict
from pathlib import Path

from extract.scoring.lift import build_concept_index, lift_edges, load_jsonl, reachable_within

ROOT = Path(__file__).resolve().parents[2]
SEED = 20240614
DISCIPLINES = ["group_theory", "ring_theory", "field_theory", "linear_algebra"]
N_TRIALS = 20


def concept_order_map(concepts, judson_node_order):
    order = {}
    for concept in concepts:
        positions = [
            judson_node_order[r["node_id"]]
            for r in concept["realizations"]
            if r["source"] == "judson" and r["node_id"] in judson_node_order
        ]
        if positions:
            order[concept["id"]] = min(positions)
    return order


from extract.scoring.small_sample import annotate_rate


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-hops", type=int, default=3)
    parser.add_argument("--concepts", type=Path, default=ROOT / "data/concepts_fields/concepts.jsonl")
    parser.add_argument("--judson-edges", type=Path, default=ROOT / "data/judson_fields/edges.jsonl")
    parser.add_argument("--mathlib-edges", type=Path, default=ROOT / "data/mathlib_fields1/edges.jsonl")
    parser.add_argument("--judson-nodes", type=Path, default=ROOT / "data/judson_fields/nodes.jsonl")
    parser.add_argument("--out", type=Path, default=ROOT / "data/scores/fields_v1/cross_discipline.json")
    args = parser.parse_args(argv)

    concepts = load_jsonl(args.concepts)
    cmap = {c["id"]: c for c in concepts}
    judson_edges = load_jsonl(args.judson_edges)
    ml_edges = load_jsonl(args.mathlib_edges)
    node_order = {n["id"]: i for i, n in enumerate(load_jsonl(args.judson_nodes))}
    corder = concept_order_map(concepts, node_order)

    # aligned concepts: those with at least one mathlib realization
    aligned = {
        c["id"] for c in concepts
        if any(r["source"] == "mathlib" for r in c.get("realizations", []))
    }

    index = build_concept_index(concepts)
    lifted = lift_edges(judson_edges, index, "judson")

    # mathlib concept adjacency for reachability
    ml_lifted = lift_edges(ml_edges, index, "mathlib")
    adj = defaultdict(set)
    for (src, dst, rel) in ml_lifted:
        adj[src].add(dst)

    # cross-discipline pairs, kept separate per relation and combined:
    # field theory depends on linear algebra mostly in PROOFS (degree language
    # in statements), so a statement-only view misses the real dependency.
    pair_edges = defaultdict(list)  # (d1, d2) -> [(src, dst, rel)]
    for (src, dst, rel) in lifted:
        d1 = cmap.get(src, {}).get("discipline")
        d2 = cmap.get(dst, {}).get("discipline")
        if d1 and d2 and d1 != d2 and d1 in DISCIPLINES and d2 in DISCIPLINES:
            pair_edges[(d1, d2)].append((src, dst, rel))

    rng = random.Random(SEED)
    aligned_by_disc = defaultdict(list)
    for cid in sorted(aligned):
        d = cmap.get(cid, {}).get("discipline")
        if d in DISCIPLINES:
            aligned_by_disc[d].append(cid)

    def evaluate(testable, pool, rng):
        hit1 = sum(1 for s, t in testable if reachable_within(adj, s, t, 1))
        hit3 = sum(1 for s, t in testable if reachable_within(adj, s, t, args.max_hops))
        null1_rates, null3_rates = [], []
        for _ in range(N_TRIALS):
            n1 = n3 = tot = 0
            for s, t in testable:
                if len(pool) < 2:
                    continue
                t2 = rng.choice(pool)
                if t2 == s:
                    continue
                tot += 1
                if reachable_within(adj, s, t2, 1):
                    n1 += 1
                if reachable_within(adj, s, t2, args.max_hops):
                    n3 += 1
            if tot:
                null1_rates.append(n1 / tot)
                null3_rates.append(n3 / tot)
        result = {
            "edges": len(testable),
            "rate_hop1": round(hit1 / len(testable), 4) if testable else None,
            "null_hop1": round(sum(null1_rates) / len(null1_rates), 4) if null1_rates else None,
            "rate_hop3": round(hit3 / len(testable), 4) if testable else None,
            "null_hop3": round(sum(null3_rates) / len(null3_rates), 4) if null3_rates else None,
        }
        # Brief 7 A4: small-sample rule — rates under 20 items carry exact
        # p-values against their nulls and a Clopper-Pearson interval, and get
        # no interpretive claim in the findings
        if testable and len(testable) < 20:
            n1 = sum(null1_rates) / len(null1_rates) if null1_rates else None
            n3 = sum(null3_rates) / len(null3_rates) if null3_rates else None
            if n1 is not None:
                result["hop1_annotation"] = annotate_rate(hit1, len(testable), round(n1, 4))
            if n3 is not None:
                result["hop3_annotation"] = annotate_rate(hit3, len(testable), round(n3, 4))
        return result

    out = {}
    for (d1, d2), edges in sorted(pair_edges.items()):
        pool = aligned_by_disc[d2]
        stmt = [(s, t) for s, t, r in edges if r == "statement_uses" and s in aligned and t in aligned]
        proof = [(s, t) for s, t, r in edges if r == "proof_uses" and s in aligned and t in aligned]
        both = sorted({(s, t) for s, t, r in edges if s in aligned and t in aligned})
        out[f"{d1}->{d2}"] = {
            "total_edges": len(edges),
            "statement": evaluate(stmt, pool, rng),
            "proof": evaluate(proof, pool, rng),
            "either_relation": evaluate(both, pool, rng),
        }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({k: v["either_relation"] for k, v in out.items()}, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
