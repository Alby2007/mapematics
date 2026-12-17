"""Order-theory bridge analogies (Brief 10 D2, supplement): dependency analysis
and statement-token similarity between order_theory and the algebra disciplines.

Adaptation note (fixed before running): the v3 statement/proof-reuse detectors
embed textbook concepts; for mathlib-node bridges we use the same inclusion rule
(Brief 6: a pair needs evidence in both directions to count) over dependency
edges and statement-token cosine similarity on mathlib declarations. Documented
as the v2-application of the frozen detector ideas, not a re-tuning.

Outputs: data/bridges_order/{dependencies_order.jsonl, analogies_statement_order.jsonl,
analogies_null.json}
"""
import json
import math
import random
import re
from collections import defaultdict
from pathlib import Path

from extract.scoring.lift import load_jsonl

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/bridges_order"
TOKEN_RE = re.compile(r"[A-Za-z][A-Za-z0-9_'.]+")

ORDER_TOKENS = {"OrderIso", "OrderEmbedding", "GaloisConnection", "GaloisInsertion", "Lattice",
                "BooleanAlgebra", "CompleteLattice", "sSup", "sInf", "IsLUB", "IsGLB", "Monotone",
                "OrderHom", "Sup", "Inf", "OrderDual"}


def main():
    OUT.mkdir(exist_ok=True)
    # dependency analysis: edges from the order extraction crossing into algebra modules
    edges_path = ROOT / "data/mathlib_order/edges.jsonl"
    n_cross = 0
    cross = defaultdict(list)
    if edges_path.exists():
        for e in load_jsonl(edges_path):
            src_mod = e.get("src_module") or ""
            tgt_mod = e.get("tgt_module") or ""
            so = "Order" in src_mod
            ta = any(k in tgt_mod for k in ("GroupTheory", "RingTheory", "FieldTheory", "LinearAlgebra"))
            sa = any(k in src_mod for k in ("GroupTheory", "RingTheory", "FieldTheory", "LinearAlgebra"))
            to = "Order" in tgt_mod
            if (so and ta) or (sa and to):
                n_cross += 1
                key = (src_mod.split(".")[1] if "." in src_mod else src_mod,
                       tgt_mod.split(".")[1] if "." in tgt_mod else tgt_mod)
                cross[key].append(e)
    print(f"cross-discipline dependency edges: {n_cross} in {len(cross)} module pairs")
    with open(OUT / "dependencies_order.jsonl", "w", encoding="utf-8", newline="\n") as f:
        for (s, t), es in sorted(cross.items(), key=lambda kv: -len(kv[1])):
            f.write(json.dumps({"src_area": s, "tgt_area": t, "n_edges": len(es),
                                "examples": [x.get("tgt", "") for x in es[:5]]}, ensure_ascii=False) + "\n")

    # statement-token cosine similarity between order nodes and algebra nodes
    nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib_fields1/nodes.jsonl")}
    algebra = {}
    for nid, n in nodes.items():
        d = n.get("discipline")
        if d in ("group_theory", "ring_theory", "field_theory", "linear_algebra") and n.get("statement"):
            algebra[nid] = n
    order = {}
    for r in load_jsonl(ROOT / "data/mathlib_order/nodes.jsonl"):
        if r.get("statement") and r.get("kind") in ("theorem", "lemma", "def", "definition"):
            order[r.get("name") or r["id"]] = r
    print(f"similarity pool: {len(order)} order x {len(algebra)} algebra")

    def tokens(s):
        return set(t.lower() for t in TOKEN_RE.findall(s or "") if len(t) > 3)

    def tf(toks):
        return toks  # binary tf, cosine over union below

    order_vec = {nid: tf(tokens(r.get("statement") or r.get("type") or "")) for nid, r in order.items() if (r.get("statement") or r.get("type"))}
    algebra_vec = {nid: tf(tokens(n.get("statement") or "")) for nid, n in algebra.items()}

    # cap pools deterministically for the O(n*m) scan: order statements with
    # lattice/substructure vocabulary first, alphabetical within
    okeys = sorted(order_vec, key=lambda k: (0 if any(t in (order[k].get("statement") or order[k].get("type") or "") for t in ORDER_TOKENS) else 1, k))[:1500]
    akeys = sorted(algebra_vec)[:4000]
    rows = []
    for ok in okeys:
        ot = order_vec[ok]
        if len(ot) < 4:
            continue
        for ak in akeys:
            at = algebra_vec[ak]
            if len(at) < 4:
                continue
            inter = len(ot & at)
            if inter < 5:
                continue
            cos = inter / math.sqrt(len(ot) * len(at))
            if cos >= 0.45:
                rows.append({"order_node": ok, "algebra_node": ak, "score": round(cos, 4),
                             "order_discipline": "order_theory",
                             "algebra_discipline": algebra[ak].get("discipline")})
    rows.sort(key=lambda r: -r["score"])
    print(f"statement-similarity pairs (cos>=0.45): {len(rows)}")
    with open(OUT / "analogies_statement_order.jsonl", "w", encoding="utf-8", newline="\n") as f:
        for r in rows[:500]:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")

    # null: reshuffle algebra-node discipline labels among the pool, same scan
    # threshold count comparison — label permutation, fixed seed, 10 trials
    rng = random.Random(20261217)
    null_counts = []
    adiscs = [algebra[k].get("discipline") for k in akeys]
    for _ in range(10):
        perm = rng.sample(adiscs, len(adiscs))
        # count only: how many pairs pass threshold when statements are paired
        # with permuted order/algebra assignment — shuffle algebra keys instead
        shuffled = rng.sample(akeys, len(akeys))
        cnt = 0
        for ok in okeys[:400]:
            ot = order_vec[ok]
            if len(ot) < 4:
                continue
            for ak in shuffled[:1000]:
                at = algebra_vec[ak]
                if len(at) < 4:
                    continue
                inter = len(ot & at)
                if inter >= 5 and inter / math.sqrt(len(ot) * len(at)) >= 0.45:
                    cnt += 1
        null_counts.append(cnt)
    # real restricted count over the same sub-sample for comparability
    real_cnt = 0
    for ok in okeys[:400]:
        ot = order_vec[ok]
        if len(ot) < 4:
            continue
        for ak in akeys[:1000]:
            at = algebra_vec[ak]
            if len(at) < 4:
                continue
            inter = len(ot & at)
            if inter >= 5 and inter / math.sqrt(len(ot) * len(at)) >= 0.45:
                real_cnt += 1
    mean = sum(null_counts) / len(null_counts)
    print(f"similarity null (restricted scan): mean {mean:.1f}, max {max(null_counts)}, real {real_cnt}")
    with open(OUT / "analogies_null.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump({"trials": 10, "seed": 20261217,
                   "method": "algebra-statement shuffle over the restricted scan window",
                   "null_mean": mean, "null_max": max(null_counts), "real": real_cnt}, f, indent=2)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
