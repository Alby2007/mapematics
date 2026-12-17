"""Generate both arms at the frozen budget (3000 each, 60/20/20 B/D/I).

Guided: atlas-distance-2 pairs + theorem hypotheses + bridge templates.
Blind: uniform random over the same grammar, seed frozen.
Output: conjectures_guided.jsonl / conjectures_blind.jsonl — pre-fitting skeletons.
"""
import json, random, os, sys
import yaml

sys.path.insert(0, os.path.dirname(__file__))
from grammar import NUMERICS, BOOLEANS, CONST_DIVISORS, FEATURE_OPS

BUDGET = 3000
MIX = {"B": 0.6, "D": 0.2, "I": 0.2}
SEED_BLIND = 202612172

COND_INV = {"derived_length": "solvable", "nil_class": "nilpotent"}


def load_atlas_graph():
    with open(os.path.join(os.path.dirname(__file__), "..", "viewer", "data", "atlas.json"),
              encoding="utf-8") as f:
        atlas = json.load(f)
    adj = {}
    for l in atlas["links"]:
        adj.setdefault(l["src"], set()).add(l["dst"])
        adj.setdefault(l["dst"], set()).add(l["src"])
    return adj


def dist2_pairs(adj, concepts):
    """pairs of concepts within distance <=2, with a witness path"""
    out = {}
    for c in concepts:
        if c not in adj:
            continue
        for c2 in concepts:
            if c2 <= c:
                continue
            # distance 1
            if c2 in adj.get(c, set()):
                out[(c, c2)] = [c, c2]
                continue
            # distance 2
            for mid in adj.get(c, set()):
                if c2 in adj.get(mid, set()):
                    out[(c, c2)] = [c, mid, c2]
                    break
    return out


def load_mapping():
    with open(os.path.join(os.path.dirname(__file__), "guided_mapping.yaml"), encoding="utf-8") as f:
        return yaml.safe_load(f)


def hyp_pool_guided(mapping):
    pool = [()]
    for node, hs in (mapping.get("result_hypotheses") or {}).items():
        if hs:
            pool.append(tuple(hs))
    # conjunctions of two, drawn from theorem-supported booleans
    base = sorted({h for hs in (mapping.get("result_hypotheses") or {}).values() for h in hs})
    for i, h1 in enumerate(base):
        for h2 in base[i + 1:]:
            pool.append((h1, h2))
    return pool


def random_feature(rng, invariants):
    op = rng.choice(FEATURE_OPS)
    a = rng.choice(invariants)
    if op in ("prod", "ratio", "logprod", "sqrtprod", "logratio", "sqrtratio"):
        b = rng.choice(invariants)
        return (op, a, b)
    return (op, a, None)


def gen_blind():
    rng = random.Random(SEED_BLIND)
    out = []
    nb = int(BUDGET * MIX["B"])
    nd = int(BUDGET * MIX["D"])
    ni = BUDGET - nb - nd
    hypbase = BOOLEANS
    for _ in range(nb):
        target = rng.choice(NUMERICS)
        feat = random_feature(rng, NUMERICS)
        nh = rng.choices([0, 1, 2], weights=[3, 5, 2])[0]
        hyp = tuple(sorted(rng.sample(hypbase, nh)))
        direction = rng.choice(["le", "ge"])
        out.append({"form": "B", "target": target, "feat": feat, "hyp": hyp,
                    "direction": direction, "arm": "blind"})
    for _ in range(nd):
        use_const = rng.random() < 0.5
        a = rng.choice(CONST_DIVISORS) if use_const else rng.choice(NUMERICS)
        feat = random_feature(rng, NUMERICS)
        nh = rng.choices([0, 1, 2], weights=[3, 5, 2])[0]
        hyp = tuple(sorted(rng.sample(hypbase, nh)))
        out.append({"form": "D", "a": a, "feat": feat, "hyp": hyp, "arm": "blind"})
    for _ in range(ni):
        inv = rng.choice(NUMERICS)
        prop = rng.choice(BOOLEANS)
        nh = rng.choices([0, 1, 2], weights=[3, 5, 2])[0]
        hyp = tuple(sorted(rng.sample(hypbase, nh)))
        direction = rng.choice(["gt", "lt"])
        out.append({"form": "I", "inv": inv, "prop": prop, "hyp": hyp,
                    "direction": direction, "arm": "blind"})
    return out


def gen_guided():
    mapping = load_mapping()
    # list-valued corrected mapping, numerics only
    inv2c = {k: v for k, v in mapping["invariant_to_concept"].items() if v and k in NUMERICS}
    concepts = sorted({c for cs in inv2c.values() for c in cs})
    # corrected evidence graph: atlas links + mathlib co-usage/direct, hub-excluded
    import evidence_graph as eg
    adj_full, scanned = eg.build_graph(concepts)
    degs = eg.degrees(adj_full, concepts)
    dsorted = sorted(degs.values())
    if dsorted:
        cutoff = dsorted[min(len(dsorted) - 1, int(len(dsorted) * 0.95))]
    else:
        cutoff = 0
    hubs = {c for c in concepts if c in eg.GENERIC_HUBS or degs.get(c, 0) > max(cutoff, 1)}
    adj = {c: {nb for nb in nbs if nb not in hubs}
           for c, nbs in adj_full.items() if c not in hubs}
    pairs = dist2_pairs(adj, [c for c in concepts if c not in hubs])
    hyp_pool = hyp_pool_guided(mapping)
    rng = random.Random(202612171)  # fixed ordering seed for guided sampling
    # invert mapping: concept -> invariants
    c2inv = {}
    for inv, cs in inv2c.items():
        for c in cs:
            c2inv.setdefault(c, []).append(inv)

    pair_list = []
    for (c1, c2), path in pairs.items():
        for i1 in c2inv.get(c1, []):
            for i2 in c2inv.get(c2, []):
                if i1 != i2:
                    pair_list.append((i1, i2, path))
    rng.shuffle(pair_list)

    out = []
    nb = int(BUDGET * MIX["B"])
    nd = int(BUDGET * MIX["D"])
    ni = BUDGET - nb - nd
    # B forms: target/feature from atlas pairs, hypotheses from theorem pool
    made = 0
    pi = 0
    attempts = 0
    while made < nb and pair_list and attempts < nb * 30:
        attempts += 1
        i1, i2, path = pair_list[pi % len(pair_list)]
        pi += 1
        if rng.random() < 0.5:
            i1, i2 = i2, i1
        target = i1
        op = rng.choice(["id", "prod", "ratio", "log", "sqrt"])
        if op in ("id", "log", "sqrt"):
            feat = (op, i2, None)
        else:
            other = rng.choice([inv for inv in inv2c if inv != i2])
            feat = (op, i2, other)
        if op == "id" and i2 == target:
            continue
        hyp = rng.choice(hyp_pool)
        direction = rng.choice(["le", "ge"])
        out.append({"form": "B", "target": target, "feat": feat, "hyp": hyp,
                    "direction": direction, "arm": "guided",
                    "evidence": {"path": path, "concepts": [i1, i2]}})
        made += 1
    # D forms: invariant a from atlas pairs; constants allowed same as blind
    made = 0
    while made < nd and pair_list:
        i1, i2, path = pair_list[rng.randrange(len(pair_list))]
        a = i1 if rng.random() < 0.6 else rng.choice(CONST_DIVISORS)
        feat = ("id", i2, None)
        hyp = rng.choice(hyp_pool)
        out.append({"form": "D", "a": a, "feat": feat, "hyp": hyp, "arm": "guided",
                    "evidence": {"path": path}})
        made += 1
    # I forms: threshold invariant from mapped invariants, prop from theorem booleans
    mapped_invs = sorted(inv2c)
    made = 0
    props = sorted({h for hs in mapping["result_hypotheses"].values() for h in hs} | {"solvable", "abelian", "nilpotent"})
    while made < ni:
        inv = rng.choice(mapped_invs)
        prop = rng.choice(props)
        hyp = rng.choice(hyp_pool)
        direction = rng.choice(["gt", "lt"])
        out.append({"form": "I", "inv": inv, "prop": prop, "hyp": hyp,
                    "direction": direction, "arm": "guided",
                    "evidence": {"concept": inv2c.get(inv)}})
        made += 1
    return out


def write_arm(name, rows):
    path = os.path.join(os.path.dirname(__file__), f"conjectures_{name}.jsonl")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for r in rows:
            r2 = dict(r)
            if isinstance(r2.get("feat"), (list, tuple)):
                r2["feat"] = list(r2["feat"])
            if isinstance(r2.get("hyp"), tuple):
                r2["hyp"] = list(r2["hyp"])
            f.write(json.dumps(r2) + "\n")
    print(f"{name}: {len(rows)} candidates -> {path}")


if __name__ == "__main__":
    write_arm("guided", gen_guided())
    write_arm("blind", gen_blind())
