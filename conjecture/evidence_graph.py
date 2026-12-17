"""Build the corrected concept evidence graph for the guided arm.

Sources (frozen in corrected freeze 2):
1. atlas links (dependency/analogy/prediction) — viewer/data/atlas.json
2. mathlib statement dependencies — data/mathlib/edges.jsonl:
   a. direct: a statement_uses edge between realization nodes of two concepts
   b. co-usage: two realization nodes used by the same statement (shared src)

HUB RULE (frozen): a concept may not appear in a distance<=2 evidence path —
as intermediate OR endpoint — if it is in GENERIC_HUBS or its evidence-graph
degree exceeds HUB_DEGREE (set at the 95th percentile, recorded). Hubs make
every pair look related; the evidence would mean nothing.
"""
import json, os
from collections import defaultdict

GENERIC_HUBS = {"finite-group", "group", "subgroup", "set", "type", "monoid",
                "ring", "field", "module", "vector-space"}
HUB_PERCENTILE = 0.95

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_concept_realizations():
    rows = [json.loads(l) for l in open(os.path.join(BASE, "data/concepts/v3/concepts.jsonl"), encoding="utf-8")]
    c2m = {}
    for r in rows:
        ml = [rz["node_id"] for rz in r.get("realizations", []) if rz.get("source") == "mathlib"]
        if ml:
            c2m[r["id"]] = ml
    return c2m


def atlas_edges():
    with open(os.path.join(BASE, "viewer/data/atlas.json"), encoding="utf-8") as f:
        atlas = json.load(f)
    edges = defaultdict(set)
    for l in atlas["links"]:
        edges[l["src"]].add(l["dst"])
        edges[l["dst"]].add(l["src"])
    return edges


def mathlib_concept_edges(c2m):
    """scan edges.jsonl once; build concept adjacency from direct edges and co-usage"""
    node2concept = {}
    for c, nodes in c2m.items():
        for nd in nodes:
            node2concept.setdefault(nd, set()).add(c)
    realset = set(node2concept)
    direct = defaultdict(set)
    cosrc = defaultdict(set)  # src -> set of realization dsts
    path = os.path.join(BASE, "data/mathlib/edges.jsonl")
    scanned = 0
    with open(path, encoding="utf-8") as f:
        for line in f:
            scanned += 1
            try:
                e = json.loads(line)
            except json.JSONDecodeError:
                continue
            s, d = e.get("src"), e.get("dst")
            if d in realset:
                cosrc[s].add(d)
                if s in realset:
                    direct[s].add(d)
                    direct[d].add(s)
    cadj = defaultdict(set)
    for a, bs in direct.items():
        for b in bs:
            for ca in node2concept.get(a, ()):
                for cb in node2concept.get(b, ()):
                    if ca != cb:
                        cadj[ca].add(cb)
                        cadj[cb].add(ca)
    for s, dsts in cosrc.items():
        if len(dsts) < 2:
            continue
        cs = set()
        for d in dsts:
            cs |= node2concept.get(d, set())
        for ca in cs:
            for cb in cs:
                if ca != cb:
                    cadj[ca].add(cb)
    return cadj, scanned


def build_graph(mapped_concepts):
    """final evidence graph restricted to mapped concepts + their neighbors"""
    c2m = load_concept_realizations()
    atl = atlas_edges()
    madj, scanned = mathlib_concept_edges(c2m)
    adj = defaultdict(set)
    concepts = set(mapped_concepts)
    for c in concepts:
        for nb in atl.get(c, set()):
            if nb in concepts:
                adj[c].add(nb)
        for nb in madj.get(c, set()):
            if nb in concepts:
                adj[c].add(nb)
    return adj, scanned


def degrees(adj, concepts):
    return {c: len(adj.get(c, set())) for c in concepts}


if __name__ == "__main__":
    c2m = load_concept_realizations()
    print(f"concepts with mathlib realizations: {len(c2m)}")
    madj, scanned = mathlib_concept_edges(c2m)
    print(f"scanned {scanned} mathlib edges")
    targets = ["conjugacy-class", "centralizer", "commutator-subgroup", "nilpotent-group",
               "derived-series", "center", "order-of-element"]
    for t in targets:
        print(f"  {t}: mathlib-evidence neighbors = {sorted(madj.get(t, set()))[:6]}")
