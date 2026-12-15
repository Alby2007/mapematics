"""Lift node-level graphs to the concept level.

Concept A depends on concept B in a source if any realization of A has an
edge to any realization of B. A node may realize several concepts (e.g. a
structure that is both the definition of one concept and a key fact of
another), so the node-to-concept map is multi-valued and one node edge can
generate several concept edges.

Relations (statement_uses/proof_uses) are kept separate. Edges whose
endpoints land in the same concept are dropped: those are the mention/twin
self-links the brief excludes, plus intra-concept API structure that is
meaningless as a dependency.
"""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path


def load_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def build_concept_index(concepts):
    """node id -> set of concept ids, per source, over all realization roles."""
    index = {"mathlib": defaultdict(set), "judson": defaultdict(set)}
    for concept in concepts:
        for realization in concept["realizations"]:
            index[realization["source"]][realization["node_id"]].add(concept["id"])
    return index


def lift_edges(edges, index, source):
    """Lift node edges to concept edges for one source.

    Returns {(src_concept, dst_concept, relation): [backing node edges]}.
    Intra-concept edges are dropped.
    """
    lifted = {}
    for edge in edges:
        srcs = index[source].get(edge["src"])
        dsts = index[source].get(edge["dst"])
        if not srcs or not dsts:
            continue
        for src in srcs:
            for dst in dsts:
                if src == dst:
                    continue
                key = (src, dst, edge["relation"])
                lifted.setdefault(key, []).append(edge)
    return lifted


def reachable_within(adj, src, dst, max_hops):
    """BFS up to max_hops in dependency direction (src depends on ... depends on dst)."""
    if src == dst:
        return 0
    frontier = {src}
    seen = {src}
    for depth in range(1, max_hops + 1):
        nxt = set()
        for node in frontier:
            nxt |= adj.get(node, set())
        if dst in nxt:
            return depth
        nxt -= seen
        seen |= nxt
        frontier = nxt
        if not frontier:
            return None
    return None
