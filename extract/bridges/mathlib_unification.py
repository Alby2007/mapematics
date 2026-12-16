"""E2.3: mathlib's own unification detector.

Pairs of concepts (one group-theory, one ring-theory) whose mathlib realizations
are both specialisations of the same more general declaration. Detected through
the pinned mathlib dependency graph: take each realization's dependency closure
(out-edges, both statement and proof uses, up to 3 hops) and find shared
declarations. The shared declaration is the candidate generalisation and is
recorded with the pair.

Scoring: ubiquitous declarations (operations, typeclass plumbing) are shared by
everything, so a shared declaration is weighted by how RARE it is among concept
realizations' closures — weight = 1 / (number of union-scope concept closures
containing it). Score = weight of the best shared declaration.

Output: data/bridges/analogies_mathlib.jsonl
  {group_concept, ring_concept, score, shared, shared_statement} sorted desc.

Deterministic — pure graph computation, no randomness.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.mathlib_unification
"""

from __future__ import annotations

import json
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
    print("loading union alignment + concepts...")
    alignment = {a["judson_concept_id"]: a for a in
                 (json.loads(l) for l in open(ROOT / "data/alignment/rings_v1.1/alignment_union.jsonl", encoding="utf-8") if l.strip())}
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_rings/judson_concepts.jsonl", encoding="utf-8") if l.strip()]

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

    # mathlib realizations per concept (union alignment)
    reals = {}
    for cid, rec in alignment.items():
        nodes = [r["node_id"] for r in rec.get("mathlib_realizations", [])]
        if nodes and cid in discipline:
            reals[cid] = nodes

    print("loading mathlib union graph...")
    ml_edges = [json.loads(l) for l in open(ROOT / "data/mathlib_rings3/edges.jsonl", encoding="utf-8") if l.strip()]
    out_adj = defaultdict(set)
    for e in ml_edges:
        out_adj[e["src"]].add(e["dst"])

    ml_nodes = {n["id"]: n for n in (json.loads(l) for l in open(ROOT / "data/mathlib_rings3/nodes.jsonl", encoding="utf-8") if l.strip())}

    def closure(start_nodes, max_hops=MAX_HOPS):
        seen = {}
        frontier = list(start_nodes)
        for hop in range(1, max_hops + 1):
            nxt = []
            for node in frontier:
                for dep in out_adj.get(node, ()):
                    if dep not in seen and dep not in start_nodes:
                        seen[dep] = hop
                        nxt.append(dep)
            frontier = nxt
            if not frontier:
                break
        return seen

    print("computing dependency closures...")
    closures = {}
    for cid, nodes in reals.items():
        closures[cid] = closure(set(nodes))

    # rarity weights: inverse-document-frequency over the WHOLE union graph —
    # a declaration every mathlib proof uses (le_trans, Quot.ind, typeclass
    # plumbing) must score low no matter which small sample of closures we look
    # at. df = number of union-graph declarations that use it (in-degree).
    import math
    indeg = defaultdict(int)
    for e in ml_edges:
        indeg[e["dst"]] += 1
    total_nodes = max(len(ml_nodes), 1)

    def idf(node):
        return math.log(total_nodes / (1 + indeg.get(node, 0)))

    # B1 (Brief 5): exclude structure projections and typeclass axioms entirely.
    # - projections: parent-class projections named `.to<Something>` (mechanical)
    # - typeclass axioms: leaf names of the algebraic axiom fields, fixed documented list
    import re as _re
    PROJECTION = _re.compile(r"\.to[A-Z]")
    AXIOM_LEAVES = {
        "mul_assoc", "add_assoc", "one_mul", "mul_one", "zero_add", "add_zero",
        "add_comm", "mul_comm", "left_distrib", "right_distrib", "mul_add", "add_mul",
        "neg_add_cancel", "add_neg_cancel", "sub_eq_add_neg", "nsmul_eq_mul", "npow_eq_pow",
        "inv_mul_cancel", "mul_inv_cancel", "add_left_neg", "zero_mul", "mul_zero",
        "add_left_comm", "add_right_comm", "mul_left_comm", "mul_right_comm",
    }

    def is_excluded(node):
        if PROJECTION.search(node):
            return True
        leaf = node.split(".")[-1]
        if leaf in AXIOM_LEAVES:
            return True
        return False

    max_idf = math.log(total_nodes)
    # closures still counted for reporting
    popularity = defaultdict(int)
    for cid, clo in closures.items():
        for node in clo:
            popularity[node] += 1

    group_ids = sorted(c for c in closures if discipline[c] == "group")
    ring_ids = sorted(c for c in closures if discipline[c] == "ring")
    print(f"concepts with realizations: {len(group_ids)} group, {len(ring_ids)} ring")

    pairs = []
    for gid in group_ids:
        gclo = closures[gid]
        for rid in ring_ids:
            shared = {s for s in (set(gclo) & set(closures[rid])) if not is_excluded(s)}
            if not shared:
                continue
            # best shared declaration by inverse-document-frequency
            best = max(shared, key=idf)
            depth = min(gclo.get(best, MAX_HOPS), closures[rid].get(best, MAX_HOPS))
            score = (idf(best) / max_idf) * (1.0 + 0.25 * (MAX_HOPS - depth)) / 1.75
            pairs.append({
                "group_concept": gid,
                "ring_concept": rid,
                "score": round(score, 5),
                "shared": best,
                "shared_indegree": indeg.get(best, 0),
                "shared_statement": str((ml_nodes.get(best) or {}).get("statement") or "")[:200],
                "n_shared": len(shared),
            })
    pairs.sort(key=lambda p: -p["score"])

    out = ROOT / "data/bridges/analogies_mathlib.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for p in pairs:
            fh.write(json.dumps(p, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(pairs)} pairs with shared generalisations; top 10:")
    for p in pairs[:10]:
        print(f"  {p['score']:.4f}  {p['group_concept']} <-> {p['ring_concept']}  shared: {p['shared'][:60]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
