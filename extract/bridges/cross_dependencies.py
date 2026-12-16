"""E1: cross-discipline dependency analysis (Brief 4 Part E1).

Dependencies (one field built from the other) are distinct from analogies.
This script reports:

1. The Judson cross-discipline edges (ring-chapter blocks depending on
   group-chapter concepts), each with its confirmation status: does the ring
   concept's mathlib realization reach the group concept's mathlib realization
   within 3 hops in the union dependency graph?
2. A null model: the same computation for random ring-result/group-concept
   pairs (fixed seed), giving the baseline confirmation rate.
3. The mathlib side: which group-theory declarations do ring-theory
   declarations in the union graph depend on most (the mathematical
   foundations ring theory reuses), with counts.

Output: data/bridges/cross_dependencies.json
        data/bridges/cross_edges_report.jsonl (per-edge confirmation detail)

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.cross_dependencies
"""

from __future__ import annotations

import json
import random
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

RING_CHAPTERS = ("rings", "poly", "domains")
MAX_HOPS = 3


def chapter_of_node(nid: str) -> str:
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def main() -> int:
    edges = [json.loads(l) for l in open(ROOT / "data/judson_rings/edges.jsonl", encoding="utf-8") if l.strip()]
    judson_nodes = {n["id"]: n for n in (json.loads(l) for l in open(ROOT / "data/judson_rings/nodes.jsonl", encoding="utf-8") if l.strip())}
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_rings/judson_concepts.jsonl", encoding="utf-8") if l.strip()]
    alignment = {a["judson_concept_id"]: a for a in
                 (json.loads(l) for l in open(ROOT / "data/alignment/rings_v1.1/alignment_union.jsonl", encoding="utf-8") if l.strip())}

    # node -> concept map
    node_to_concept = {}
    concept_discipline = {}
    for c in concepts:
        chapters = set()
        for r in c.get("realizations", []):
            if r["source"] == "judson":
                node_to_concept.setdefault(r["node_id"], c["id"])
                if r["role"] == "defines":
                    chapters.add(chapter_of_node(r["node_id"]))
        if any(ch in RING_CHAPTERS for ch in chapters):
            concept_discipline[c["id"]] = "ring"
        elif chapters:
            concept_discipline[c["id"]] = "group"

    cross = [e for e in edges if e.get("cross_discipline")]
    print(f"judson cross-discipline edges: {len(cross)}")

    # mathlib union graph
    ml_edges = [json.loads(l) for l in open(ROOT / "data/mathlib_rings3/edges.jsonl", encoding="utf-8") if l.strip()]
    out_adj = defaultdict(set)
    for e in ml_edges:
        out_adj[e["src"]].add(e["dst"])

    def reachable_within(start_nodes, target_nodes, max_hops=MAX_HOPS):
        if not start_nodes or not target_nodes:
            return None
        targets = set(target_nodes)
        seen = set(start_nodes)
        if seen & targets:
            return 0
        frontier = set(start_nodes)
        for hop in range(1, max_hops + 1):
            nxt = set()
            for node in frontier:
                for dep in out_adj.get(node, ()):
                    if dep in targets:
                        return hop
                    if dep not in seen:
                        seen.add(dep)
                        nxt.add(dep)
            frontier = nxt
            if not frontier:
                break
        return None

    # Realization universe: the CONCEPT layer's mathlib realizations, not the
    # alignment rows. This matches scoring semantics exactly (lift + reachability
    # at concept level) and matters in practice: the union concept layer folds
    # `addOrderOf` into `order-of-element` (the additive sibling, a legitimate
    # realization) while the frozen group alignment row lists only `orderOf` —
    # and mathlib's additive/multiplicative versions are to_additive siblings
    # with no dependency path between them. Using alignment rows here reported
    # 0/9 where concept-level scoring reported 1/9; the concept layer is the
    # canonical concept definition used everywhere else, so it is authoritative.
    union_concepts = [json.loads(l) for l in
                      open(ROOT / "data/concepts_rings/concepts.union.jsonl", encoding="utf-8") if l.strip()]
    concept_reals_map = {
        c["id"]: [r["node_id"] for r in c.get("realizations", []) if r["source"] == "mathlib"]
        for c in union_concepts
    }

    def concept_reals(cid):
        return concept_reals_map.get(cid, [])

    # --- 1. per-edge confirmation ---
    reports = []
    n_confirmed = 0
    n_lifted = 0
    for e in cross:
        src_c = node_to_concept.get(e["src"])
        dst_c = node_to_concept.get(e["dst"])
        src_reals = concept_reals(src_c) if src_c else []
        dst_reals = concept_reals(dst_c) if dst_c else []
        hops = reachable_within(set(src_reals), set(dst_reals)) if src_reals and dst_reals else None
        lifted = bool(src_reals and dst_reals)
        n_lifted += lifted
        confirmed = hops is not None
        n_confirmed += confirmed
        reports.append({
            "src_node": e["src"],
            "dst_node": e["dst"],
            "src_concept": src_c,
            "dst_concept": dst_c,
            "relation": e["relation"],
            "direction_ok": chapter_of_node(e["src"]) in RING_CHAPTERS or e["src"].startswith("judson-cyclic"),
            "src_mathlib": src_reals[:3],
            "dst_mathlib": dst_reals[:3],
            "hops": hops,
            "confirmed": confirmed,
            "note": "forward reference in Judson's text" if e["src"] == "judson-cyclic-theorem-6" else "",
        })

    # --- 2. null model: random ring-source/group-target concept pairs ---
    rng = random.Random(20241215)
    ring_concepts = sorted(c for c, d in concept_discipline.items() if d == "ring" and concept_reals(c))
    group_concepts = sorted(c for c, d in concept_discipline.items() if d == "group" and concept_reals(c))
    null_confirmed = 0
    null_trials = 200
    for _ in range(null_trials):
        src = rng.choice(ring_concepts)
        dst = rng.choice(group_concepts)
        hops = reachable_within(set(concept_reals(src)), set(concept_reals(dst)))
        if hops is not None:
            null_confirmed += 1
    null_rate = null_confirmed / null_trials

    # --- 3. mathlib side: group declarations most depended on by ring declarations ---
    ml_nodes = {n["id"]: n for n in (json.loads(l) for l in open(ROOT / "data/mathlib_rings3/nodes.jsonl", encoding="utf-8") if l.strip())}
    discipline_of_ml = {}
    for nid, n in ml_nodes.items():
        discipline_of_ml[nid] = n.get("discipline")
    # count: for each group-theory mathlib node, how many ring-theory nodes use it directly
    direct_dependents = defaultdict(int)
    for e in ml_edges:
        if discipline_of_ml.get(e["src"]) == "ring_theory" and discipline_of_ml.get(e["dst"]) == "group_theory":
            direct_dependents[e["dst"]] += 1
    top_group_nodes = sorted(direct_dependents.items(), key=lambda kv: -kv[1])[:20]
    ml_cross_count = sum(
        1 for e in ml_edges
        if discipline_of_ml.get(e["src"]) == "ring_theory" and discipline_of_ml.get(e["dst"]) == "group_theory"
    )

    summary = {
        "judson_cross_edges": len(cross),
        "judson_cross_lifted": n_lifted,
        "judson_cross_confirmed": n_confirmed,
        "judson_cross_rate": round(n_confirmed / max(n_lifted, 1), 4),
        "null_model": {
            "trials": null_trials,
            "seed": 20241215,
            "confirmed": null_confirmed,
            "rate": round(null_rate, 4),
            "description": "random ring-concept/group-concept pairs, same reachability computation",
        },
        "mathlib_side": {
            "cross_edges_ring_to_group": ml_cross_count,
            "top_group_declarations_depended_on": [
                {"node": nid, "ring_dependents": cnt, "statement": str((ml_nodes.get(nid) or {}).get("statement") or "")[:140]}
                for nid, cnt in top_group_nodes
            ],
        },
    }

    with open(ROOT / "data/bridges/cross_dependencies.json", "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    with open(ROOT / "data/bridges/cross_edges_report.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for r in reports:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")

    print(json.dumps({k: v for k, v in summary.items() if k != "mathlib_side"}, indent=1))
    print(f"mathlib cross edges ring->group: {ml_cross_count}")
    print("top 5 group declarations ring theory depends on:")
    for nid, cnt in top_group_nodes[:5]:
        print(f"  {cnt:>4}  {nid}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
