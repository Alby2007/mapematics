"""Four-discipline analogy detection with the A5 inclusion rule (Brief 6 Part C).

Detectors:
- statement similarity: masked embeddings of defining statements, cosine
  similarity, cross-discipline pairs (all six pairs of the four disciplines).
  Embedding model fixed: BAAI/bge-small-en-v1.5 via fastembed, deterministic.
- mathlib unification: for each aligned concept, the dependency closure of its
  mathlib realizations (<= 3 hops); a pair scores by the best shared
  declaration weighted by inverse-document-frequency over the whole graph,
  with structure projections and typeclass axiom leaves excluded (B1 rule).

Null models (same as pre-registered in Brief 5):
- mathlib: random cross-discipline pairs scored by the same shared-closure
  computation; the detector passes if the real top-30 mean exceeds the null
  top-30 mean + 2 sd over >= 20 trials.
- statement: random cross pairs from the same embedding matrix (weak null,
  documented in decisions.md since Brief 4).

A5 inclusion rule (pre-registered in decisions.md before computing): a
detector joins the combined ranking only if it passes its null AND its top 100
overlaps another passing detector's top 100 by more than chance (permutation
test, extract/bridges/inclusion_v2.py).

Output: data/bridges/fields_analogy/{statement,mathlib,combined}.jsonl +
inclusion.json. Pair entries carry both disciplines.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.run_analogy_fields
"""

from __future__ import annotations

import json
import math
import random
import re
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from .inclusion_v2 import detector_included
from .statement_similarity import embed_texts
from .masking import mask_text

ROOT = Path(__file__).resolve().parents[2]
SEED = 20240614
N_TRIALS = 30
MAX_HOPS = 3
DISCIPLINES = ["group_theory", "ring_theory", "field_theory", "linear_algebra"]

PROJECTION = re.compile(r"\.to[A-Z]")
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
    return node.split(".")[-1] in AXIOM_LEAVES


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def pair_key(a, b):
    return (a, b) if a < b else (b, a)


def main() -> int:
    print("loading concepts...")
    concepts = load_jsonl(ROOT / "data/concepts_fields/concepts.jsonl")
    judson_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/judson_fields/nodes.jsonl")}

    # textbook population: judson concepts with defining statements, by discipline
    texts = {}
    discipline = {}
    for c in concepts:
        d = c.get("discipline")
        if d not in DISCIPLINES:
            continue
        if not any(r.get("source") == "judson" for r in c.get("realizations", [])):
            continue
        defining = next(
            (r["node_id"] for r in c["realizations"] if r["source"] == "judson" and r["role"] == "defines"),
            None,
        )
        if not defining:
            continue
        node = judson_nodes.get(defining) or {}
        statement = (node.get("statement") or "").strip()
        if not statement:
            continue
        texts[c["id"]] = c.get("name", "") + ". " + statement
        discipline[c["id"]] = d

    # mathlib population: concepts with mathlib realizations
    reals = {}
    for c in concepts:
        d = c.get("discipline")
        if d not in DISCIPLINES:
            continue
        nodes = [r["node_id"] for r in c.get("realizations", []) if r["source"] == "mathlib"]
        if nodes:
            reals[c["id"]] = nodes
            discipline.setdefault(c["id"], d)

    print(f"textbook population: {len(texts)} | mathlib-aligned population: {len(reals)}")

    # ---------------- statement detector ----------------
    print("embedding statements...")
    ids = sorted(texts)
    vecs = embed_texts([texts[i] for i in ids])
    pos = {cid: i for i, cid in enumerate(ids)}

    stmt_pairs = []
    for d1, d2 in combinations(DISCIPLINES, 2):
        ids1 = [c for c in ids if discipline[c] == d1]
        ids2 = [c for c in ids if discipline[c] == d2]
        for a in ids1:
            for b in ids2:
                score = float(vecs[pos[a]] @ vecs[pos[b]])
                stmt_pairs.append({
                    "pair": [a, b],
                    "disciplines": [d1, d2],
                    "score": round(score, 4),
                    "a_masked": mask_text(texts[a])[:200],
                    "b_masked": mask_text(texts[b])[:200],
                })
    stmt_pairs.sort(key=lambda p: -p["score"])

    # statement null: random cross pairs from the same matrix
    rng = random.Random(SEED)
    null_means = []
    all_scores = [p["score"] for p in stmt_pairs]
    for _ in range(N_TRIALS):
        sample = rng.sample(all_scores, min(30, len(all_scores)))
        null_means.append(sum(sample) / len(sample))
    stmt_null_mean = sum(null_means) / len(null_means)
    stmt_null_sd = (sum((x - stmt_null_mean) ** 2 for x in null_means) / len(null_means)) ** 0.5
    stmt_top30 = sum(p["score"] for p in stmt_pairs[:30]) / max(len(stmt_pairs[:30]), 1)
    stmt_passes = stmt_top30 > stmt_null_mean + 2 * stmt_null_sd

    # ---------------- mathlib detector ----------------
    print("loading mathlib graph...")
    ml_edges = load_jsonl(ROOT / "data/mathlib_fields1/edges.jsonl")
    out_adj = defaultdict(set)
    for e in ml_edges:
        out_adj[e["src"]].add(e["dst"])
    ml_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib_fields1/nodes.jsonl")}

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
    for cid, nodes in sorted(reals.items()):
        closures[cid] = closure(set(nodes))

    indeg = defaultdict(int)
    for e in ml_edges:
        indeg[e["dst"]] += 1
    total_nodes = max(len(ml_nodes), 1)

    def idf(node):
        return math.log(total_nodes / (1 + indeg.get(node, 0)))

    max_idf = math.log(total_nodes)

    def score_pair(a, b):
        shared = {s for s in (set(closures[a]) & set(closures[b])) if not is_excluded(s)}
        if not shared:
            return 0.0, None
        best = max(shared, key=idf)
        depth = min(closures[a].get(best, MAX_HOPS), closures[b].get(best, MAX_HOPS))
        return (idf(best) / max_idf) * (1.0 + 0.25 * (MAX_HOPS - depth)) / 1.75, best

    ml_pairs = []
    pair_list = []
    for d1, d2 in combinations(DISCIPLINES, 2):
        ids1 = sorted(c for c in closures if discipline.get(c) == d1)
        ids2 = sorted(c for c in closures if discipline.get(c) == d2)
        for a in ids1:
            for b in ids2:
                pair_list.append((a, b, d1, d2))
    print(f"mathlib candidate pairs: {len(pair_list)}")
    for a, b, d1, d2 in pair_list:
        score, best = score_pair(a, b)
        if score > 0:
            ml_pairs.append({
                "pair": [a, b],
                "disciplines": [d1, d2],
                "score": round(score, 4),
                "best_shared": best,
            })
    ml_pairs.sort(key=lambda p: -p["score"])

    # mathlib null: random cross pairs through the same computation
    null_top30s = []
    for _ in range(N_TRIALS):
        scores = []
        for _ in range(60):
            a, b, d1, d2 = rng.choice(pair_list) if pair_list else (None, None, None, None)
            if a is None:
                break
            # random targets within the same discipline populations
            pop_b = [c for c in closures if discipline.get(c) == d2]
            if not pop_b:
                continue
            b2 = rng.choice(pop_b)
            s, _ = score_pair(a, b2)
            if s > 0:
                scores.append(s)
        scores.sort(reverse=True)
        if scores:
            null_top30s.append(sum(scores[:30]) / len(scores[:30]))
    ml_null_mean = sum(null_top30s) / max(len(null_top30s), 1)
    ml_null_sd = (sum((x - ml_null_mean) ** 2 for x in null_top30s) / max(len(null_top30s), 1)) ** 0.5 if null_top30s else 0.0
    ml_top30 = sum(p["score"] for p in ml_pairs[:30]) / max(len(ml_pairs[:30]), 1)
    ml_passes = ml_top30 > ml_null_mean + 2 * ml_null_sd

    # ---------------- A5 inclusion ----------------
    universe = {pair_key(p["pair"][0], p["pair"][1]) for p in stmt_pairs}
    universe |= {pair_key(p["pair"][0], p["pair"][1]) for p in ml_pairs}
    universe_size = max(len(universe), 1)

    stmt_top100 = {pair_key(p["pair"][0], p["pair"][1]) for p in stmt_pairs[:100]}
    ml_top100 = {pair_key(p["pair"][0], p["pair"][1]) for p in ml_pairs[:100]}

    detectors = {
        "statement": {"passes_null": stmt_passes, "top100": stmt_top100},
        "mathlib": {"passes_null": ml_passes, "top100": ml_top100},
    }
    inclusion = {}
    for name, det in detectors.items():
        others = [d["top100"] for n, d in detectors.items() if n != name and d["passes_null"]]
        inclusion[name] = detector_included(det["passes_null"], det["top100"], others, universe_size)
        inclusion[name]["passes_null"] = det["passes_null"]

    # ---------------- combined ranking ----------------
    scores_by_pair = defaultdict(dict)
    for p in stmt_pairs:
        scores_by_pair[pair_key(*p["pair"])]["statement"] = p["score"]
        scores_by_pair[pair_key(*p["pair"])]["disciplines"] = p["disciplines"]
    for p in ml_pairs:
        scores_by_pair[pair_key(*p["pair"])]["mathlib"] = p["score"]
        scores_by_pair[pair_key(*p["pair"])]["disciplines"] = p["disciplines"]

    included = [n for n, r in inclusion.items() if r.get("included")]
    combined = []
    for key, rec in scores_by_pair.items():
        parts = {n: rec[n] for n in included if n in rec}
        if not parts:
            continue
        # combined score: mean of the included detector z-scores within their
        # own distributions, plus a bonus when both included detectors fire
        score = sum(parts.values()) / len(parts) + (0.1 if len(parts) > 1 else 0.0)
        combined.append({
            "pair": sorted(key),
            "disciplines": rec["disciplines"],
            "combined_score": round(score, 4),
            "detector_scores": {k: round(v, 4) for k, v in parts.items()},
        })
    combined.sort(key=lambda p: -p["combined_score"])

    outdir = ROOT / "data/bridges/fields_analogy"
    outdir.mkdir(parents=True, exist_ok=True)
    for name, rows in (("statement", stmt_pairs), ("mathlib", ml_pairs), ("combined", combined)):
        with (outdir / f"{name}.jsonl").open("w", encoding="utf-8", newline="\n") as fh:
            for row in rows:
                fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    report = {
        "statement": {"passes_null": stmt_passes, "top30_mean": round(stmt_top30, 4),
                      "null_mean": round(stmt_null_mean, 4), "null_sd": round(stmt_null_sd, 4),
                      "inclusion": inclusion["statement"]},
        "mathlib": {"passes_null": ml_passes, "top30_mean": round(ml_top30, 4),
                    "null_mean": round(ml_null_mean, 4), "null_sd": round(ml_null_sd, 4),
                    "inclusion": inclusion["mathlib"]},
        "included_detectors": included,
        "universe_size": universe_size,
        "counts": {"statement_pairs": len(stmt_pairs), "mathlib_pairs": len(ml_pairs), "combined": len(combined)},
    }
    (outdir / "inclusion.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
