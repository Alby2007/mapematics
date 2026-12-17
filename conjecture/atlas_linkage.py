"""Part E linkage: for each atlas triple, is (invariant-concept, property-concept)
within distance 2 in the corrected evidence graph, with the frozen hub rule?

Concept assignments per FREEZE15_2: invariants through numerator concept,
properties through the frozen table additions.
"""
import json, os, sys
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(__file__))


def load_mapping():
    """minimal yaml-subset parse of guided_mapping.yaml (flat key: [list] or null)"""
    out = {}
    with open(os.path.join(os.path.dirname(__file__), "guided_mapping.yaml"), encoding="utf-8") as f:
        for line in f:
            line = line.split("#")[0].rstrip()
            if not line.strip() or ":" not in line:
                continue
            key, _, val = line.partition(":")
            key = key.strip()
            val = val.strip()
            if val.startswith("["):
                items = [x.strip() for x in val.strip("[]").split(",") if x.strip()]
                out[key] = items
            elif val in ("", "null"):
                out[key] = []
    return out


RATIO_TO_NUMERATOR = {
    "cp": "comm_prob",          # cp IS commuting probability — table entry
    "psi_ratio": "psi",
    "cyc_ratio": "nr_cyclic_subgroups",
    "subs_ratio": "nr_subgroups",
    "orders_ratio": "nr_element_orders",
    "z_ratio": "z",
    "ab_ratio": "abelianization",
    "inv_ratio": "nr_involutions",
    "nsub_ratio": "nr_normal_subgroups",
}

PROP_TO_KEY = {
    "abelian": "abelian",
    "cyclic": "cyclic",
    "nilpotent": "nilpotent",
    "nil_class_le2": "nilpotent",       # freeze: nilpotent-group concept
    "supersolvable": "supersolvable",
    "solvable": "solvable",
    "metabelian": "derived_length",     # freeze: derived-series concept
    "elementary_abelian": "abelian",    # freeze: abelian concept node
    "normal_sylow_min": "normal_sylow",
    "d_le2": "d_g",
}


def build_linked_function():
    """returns f(x, prop) -> bool using evidence graph distance<=2 with hub rule"""
    from evidence_graph import (load_concept_realizations, atlas_edges,
                                mathlib_concept_edges, GENERIC_HUBS)
    mapping = load_mapping()
    # all concepts appearing in the mapping
    allc = set()
    for v in mapping.values():
        allc.update(v)
    c2m = load_concept_realizations()
    atl = atlas_edges()
    madj, _scan = mathlib_concept_edges(c2m)
    adj = defaultdict(set)
    for c in allc:
        for nb in atl.get(c, set()) | madj.get(c, set()):
            adj[c].add(nb)
            adj[nb].add(c)
    # hub rule: exclude GENERIC_HUBS + degree > 95th percentile among evidence-graph concepts
    degs = sorted((len(adj.get(c, set())) for c in allc), reverse=True)
    concepts_with_edges = [len(adj.get(c, set())) for c in allc]
    import statistics
    nonzero = sorted(d for d in concepts_with_edges)
    idx = int(0.95 * (len(nonzero) - 1)) if nonzero else 0
    hub_deg = nonzero[idx] if nonzero else 0
    hubs = set(GENERIC_HUBS) | {c for c in allc if len(adj.get(c, set())) > hub_deg and hub_deg > 0}

    def within2(src, dst):
        if src == dst:
            return True
        # BFS depth 2, not passing through hubs (as intermediate OR endpoint per freeze —
        # endpoints may be the query concepts themselves though: the freeze bars hubs from
        # evidence PATHS; if src/dst is itself a hub there is no meaningful evidence)
        if src in hubs or dst in hubs:
            return False
        frontier = [src]
        seen = {src}
        for _depth in range(2):
            nxt = []
            for u in frontier:
                for v in adj.get(u, set()):
                    if v in seen or v in hubs:
                        continue
                    if v == dst:
                        return True
                    seen.add(v)
                    nxt.append(v)
            frontier = nxt
        return False

    def linked(x, prop):
        numkey = RATIO_TO_NUMERATOR[x]
        propkey = PROP_TO_KEY[prop]
        xc = mapping.get(numkey) or []
        pc = mapping.get(propkey) or []
        if not xc or not pc:
            return False
        return any(within2(a, b) for a in xc for b in pc)

    return linked, {"hub_degree_cutoff": hub_deg, "n_hubs": len(hubs),
                    "n_concepts": len(allc)}


def main():
    linked, meta = build_linked_function()
    print("linkage graph meta:", meta)
    triples = json.load(open("conjecture/atlas_triples.json"))
    out = {}
    nlink = 0
    for t in triples:
        l = linked(t["x"], t["prop"])
        out[f"{t['x']}|{t['prop']}|{t['hyp']}"] = l
        nlink += l
    with open("data/threshold_atlas/linkage.json", "w") as f:
        json.dump({"meta": meta, "linked": out}, f)
    print(f"linked triples: {nlink}/{len(triples)}")


if __name__ == "__main__":
    main()
