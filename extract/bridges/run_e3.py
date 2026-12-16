"""E3 (Brief 5): run the analogy detectors three ways.

Runs:
- ernst_alone:   Ernst group concepts x Ernst ring concepts
- cross_jg_er:   Judson group concepts x Ernst ring concepts
- cross_eg_jr:   Ernst group concepts x Judson ring concepts
- judson_alone:  Judson group x Judson ring (rerun with the B1 rarity weighting)

Each run writes data/bridges/<run>/{statement,mathlib,combined}.jsonl plus
inclusion.json recording the pre-registered B2 test per detector.

Null models (pre-registered in decisions.md):
- mathlib unification: random pairs scored by the same shared-closure
  computation, >= 20 trials; inclusion iff real top-30 mean exceeds
  null top-30 mean + 2 sd.
- statement similarity: random cross pairs drawn from the same embedding
  matrix (weak null, documented).
- proof reuse: judson-only, no null; enters if citation pairs score above the
  statement detector's null baseline.
- structural: excluded unless it passes its Brief-4 null on rerun. It failed
  exactly in Brief 4 (real = null mean), and the cross-author runs have no
  meaningful structural null at all, so it is recorded as excluded without
  rerun — the Brief-4 result stands as its evaluation.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.run_e3
"""

from __future__ import annotations

import json
import math
import random
import re
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20240502
N_TRIALS = 30
MAX_HOPS = 3

ERNST_RING_CHAPTERS = ("intro_rings",)
JUDSON_RING_CHAPTERS = ("rings", "poly", "domains")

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


def judson_chapter(nid):
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def load_source(source):
    """Return {cid: {text, discipline, reals}} for one book."""
    out = {}
    if source == "judson":
        concepts = load_jsonl(ROOT / "data/concepts_rings/judson_concepts.jsonl")
        nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/judson_rings/nodes.jsonl")}
        alignment = {a["judson_concept_id"]: a for a in load_jsonl(ROOT / "data/alignment/rings_v1.2/alignment_union.jsonl")}
        for c in concepts:
            defining = next((r["node_id"] for r in c.get("realizations", []) if r["source"] == "judson" and r["role"] == "defines"), None)
            if not defining:
                continue
            stmt = (nodes.get(defining, {}).get("statement") or "").strip()
            if not stmt:
                continue
            chapter = judson_chapter(defining)
            disc = "ring" if chapter in JUDSON_RING_CHAPTERS else "group"
            rec = alignment.get(c["id"], {})
            out[c["id"]] = {
                "text": c.get("name", "") + ". " + stmt,
                "discipline": disc,
                "reals": [r["node_id"] for r in rec.get("mathlib_realizations", [])],
            }
    else:
        concepts = load_jsonl(ROOT / "data/concepts_ernst/ernst_concepts.jsonl")
        nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/ernst_parsed/nodes.jsonl")}
        alignment = {a["judson_concept_id"]: a for a in load_jsonl(ROOT / "data/alignment/ernst/alignment.jsonl")}
        for c in concepts:
            defining = next((r["node_id"] for r in c.get("realizations", []) if r["source"] == "ernst" and r["role"] == "defines"), None)
            if not defining:
                # fall back to any ernst realization with a statement
                defining = next((r["node_id"] for r in c.get("realizations", []) if r["source"] == "ernst"), None)
            if not defining:
                continue
            node = nodes.get(defining, {})
            stmt = (node.get("statement") or "").strip()
            if not stmt:
                continue
            chapter = (node.get("location") or {}).get("chapter", "")
            disc = "ring" if chapter in ERNST_RING_CHAPTERS else "group"
            rec = alignment.get(c["id"], {})
            out[c["id"]] = {
                "text": (c.get("name") or c["id"]) + ". " + stmt,
                "discipline": disc,
                "reals": [r["node_id"] for r in rec.get("mathlib_realizations", [])],
            }
    return out


def statement_detector(group, ring):
    """Cosine similarity of masked embeddings for all cross pairs."""
    from extract.bridges.masking import mask_text
    from extract.bridges.statement_similarity import embed_texts

    gids = sorted(group)
    rids = sorted(ring)
    gv = embed_texts([group[i]["text"] for i in gids])
    rv = embed_texts([ring[i]["text"] for i in rids])
    sims = gv @ rv.T
    rows = []
    for gi, gid in enumerate(gids):
        for ri, rid in enumerate(rids):
            rows.append({
                "group_concept": gid, "ring_concept": rid,
                "score": round(float(sims[gi, ri]), 4),
                "group_masked": mask_text(group[gid]["text"])[:200],
                "ring_masked": mask_text(ring[rid]["text"])[:200],
            })
    rows.sort(key=lambda r: -r["score"])
    return rows, sims, gids, rids


def statement_null(sims, n_trials=N_TRIALS, topk=30):
    """Pre-registered weak null: random cross pairs from the same matrix."""
    import numpy as np
    rng = random.Random(SEED)
    flat = sims.flatten().tolist()
    means, sds = [], None
    top_means = []
    for _ in range(n_trials):
        sample = rng.sample(flat, min(len(flat), 2000))
        sample.sort(reverse=True)
        top_means.append(sum(sample[:topk]) / topk)
    mean = sum(top_means) / len(top_means)
    var = sum((x - mean) ** 2 for x in top_means) / len(top_means)
    return {"null_top30_mean": round(mean, 4), "null_top30_sd": round(math.sqrt(var), 5)}


def mathlib_detector(group, ring, out_adj, indeg, total_nodes):
    """B1 rarity-weighted shared-closure detector."""
    def closure(start_nodes):
        seen = {}
        frontier = list(start_nodes)
        for hop in range(1, MAX_HOPS + 1):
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

    max_idf = math.log(total_nodes)

    def idf(node):
        return math.log(total_nodes / (1 + indeg.get(node, 0)))

    def closure_rows(group_ids, ring_ids, closures):
        rows = []
        for gid in group_ids:
            gclo = closures[gid]
            for rid in ring_ids:
                shared = {s for s in (set(gclo) & set(closures[rid])) if not is_excluded(s)}
                if not shared:
                    continue
                best = max(shared, key=idf)
                depth = min(gclo.get(best, MAX_HOPS), closures[rid].get(best, MAX_HOPS))
                score = (idf(best) / max_idf) * (1.0 + 0.25 * (MAX_HOPS - depth)) / 1.75
                rows.append({"group_concept": gid, "ring_concept": rid, "score": round(score, 4), "shared": best})
        rows.sort(key=lambda r: -r["score"])
        return rows

    greals = {cid: c["reals"] for cid, c in group.items() if c["reals"]}
    rreals = {cid: c["reals"] for cid, c in ring.items() if c["reals"]}
    # per-concept closure: BFS from the concept's realization node set
    gclo = {cid: closure(set(rs)) for cid, rs in greals.items()}
    rclo = {cid: closure(set(rs)) for cid, rs in rreals.items()}
    rows = closure_rows(sorted(gclo), sorted(rclo), {**gclo, **rclo})
    return rows, gclo, rclo


def mathlib_null(gclo, rclo, indeg, total_nodes, n_trials=N_TRIALS, topk=30):
    """Pre-registered null: random pairs scored by the same closure computation."""
    rng = random.Random(SEED + 1)
    max_idf = math.log(total_nodes)

    def idf(node):
        return math.log(total_nodes / (1 + indeg.get(node, 0)))

    gids = sorted(gclo)
    rids = sorted(rclo)
    means = []
    for _ in range(n_trials):
        scores = []
        for _t in range(300):
            g = rng.choice(gids)
            r = rng.choice(rids)
            shared = {s for s in (set(gclo[g]) & set(rclo[r])) if not is_excluded(s)}
            if not shared:
                continue
            best = max(shared, key=idf)
            depth = min(gclo[g].get(best, MAX_HOPS), rclo[r].get(best, MAX_HOPS))
            scores.append((idf(best) / max_idf) * (1.0 + 0.25 * (MAX_HOPS - depth)) / 1.75)
        scores.sort(reverse=True)
        if len(scores) >= topk:
            means.append(sum(scores[:topk]) / topk)
    if not means:
        return {"null_top30_mean": 0.0, "null_top30_sd": 0.0}
    mean = sum(means) / len(means)
    var = sum((x - mean) ** 2 for x in means) / len(means)
    return {"null_top30_mean": round(mean, 4), "null_top30_sd": round(math.sqrt(var), 5)}


def top30_mean(rows):
    if len(rows) < 1:
        return 0.0
    top = rows[:30]
    return round(sum(r["score"] for r in top) / len(top), 4)


def main() -> int:
    print("loading sources...")
    judson = load_source("judson")
    ernst = load_source("ernst")
    print(f"judson concepts: {len(judson)}, ernst: {len(ernst)}")

    print("loading mathlib graph...")
    ml_edges = load_jsonl(ROOT / "data/mathlib_rings3/edges.jsonl")
    out_adj = defaultdict(set)
    indeg = defaultdict(int)
    for e in ml_edges:
        out_adj[e["src"]].add(e["dst"])
        indeg[e["dst"]] += 1
    total_nodes = len({n["id"] for n in load_jsonl(ROOT / "data/mathlib_rings3/nodes.jsonl")})

    def split(source_concepts, discipline):
        group = {cid: c for cid, c in source_concepts.items() if c["discipline"] == "group"}
        ring = {cid: c for cid, c in source_concepts.items() if c["discipline"] == "ring"}
        return group, ring

    jg, jr = split(judson, None)
    eg, er = split(ernst, None)

    runs = {
        "ernst_alone": (eg, er),
        "cross_jg_er": (jg, er),
        "cross_eg_jr": (eg, jr),
        "judson_alone": (jg, jr),
    }

    for run_name, (group, ring) in runs.items():
        print(f"\n=== {run_name}: {len(group)} group x {len(ring)} ring ===")
        outdir = ROOT / "data/bridges" / run_name
        outdir.mkdir(parents=True, exist_ok=True)
        inclusion = {}

        # --- statement similarity ---
        print("  statement detector...")
        rows, sims, gids, rids = statement_detector(group, ring)
        with open(outdir / "statement.jsonl", "w", encoding="utf-8", newline="\n") as fh:
            for r in rows:
                fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
        real_top = top30_mean(rows)
        null = statement_null(sims)
        passes = real_top > null["null_top30_mean"] + 2 * null["null_top30_sd"]
        inclusion["statement"] = {"real_top30_mean": real_top, **null, "passes": passes}
        print(f"    real top30 {real_top} vs null {null['null_top30_mean']}+2sd — {'INCLUDED' if passes else 'excluded'}")

        # --- mathlib unification ---
        print("  mathlib detector...")
        mrows, gclo, rclo = mathlib_detector(group, ring, out_adj, indeg, total_nodes)
        with open(outdir / "mathlib.jsonl", "w", encoding="utf-8", newline="\n") as fh:
            for r in mrows:
                fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
        real_top_m = top30_mean(mrows)
        nullm = mathlib_null(gclo, rclo, indeg, total_nodes)
        passes_m = real_top_m > nullm["null_top30_mean"] + 2 * nullm["null_top30_sd"]
        inclusion["mathlib"] = {"real_top30_mean": real_top_m, **nullm, "passes": passes_m}
        print(f"    real top30 {real_top_m} vs null {nullm['null_top30_mean']}+2sd — {'INCLUDED' if passes_m else 'excluded'}")

        # --- structural: excluded per pre-registration (failed exactly in Brief 4) ---
        inclusion["structural"] = {"passes": False, "note": "failed its null exactly in Brief 4 (real = null mean); excluded per the pre-registered rule"}

        # --- proof reuse: judson-only runs reuse the existing output ---
        if run_name in ("judson_alone",):
            pr_path = ROOT / "data/bridges/analogies_proofreuse.jsonl"
            if pr_path.exists():
                pr_rows = load_jsonl(pr_path)
                stmt_null_thresh = inclusion["statement"]["null_top30_mean"] + 2 * inclusion["statement"]["null_top30_sd"]
                passes_pr = bool(pr_rows) and (sum(r["score"] for r in pr_rows[:30]) / min(30, len(pr_rows))) > stmt_null_thresh
                inclusion["proofreuse"] = {
                    "passes": passes_pr,
                    "note": "no null — citation-conditioned ranking; passes iff citation pairs score above the statement null baseline",
                    "mean_top": round(sum(r["score"] for r in pr_rows[:30]) / min(30, len(pr_rows)), 4) if pr_rows else 0.0,
                    "baseline": round(stmt_null_thresh, 4),
                }
                with open(outdir / "proofreuse.jsonl", "w", encoding="utf-8", newline="\n") as fh:
                    for r in pr_rows:
                        fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
        else:
            inclusion["proofreuse"] = {"passes": False, "note": "judson-only detector — Ernst has almost no proofs (inquiry-based)"}

        # --- combined ranking over included detectors ---
        detector_rows = {}
        for det, fname in (("statement", "statement.jsonl"), ("mathlib", "mathlib.jsonl"), ("proofreuse", "proofreuse.jsonl")):
            if inclusion.get(det, {}).get("passes") and (outdir / fname).exists():
                detector_rows[det] = {(r["group_concept"], r["ring_concept"]): r for r in load_jsonl(outdir / fname)}
        norms = {}
        for det, rows_d in detector_rows.items():
            scores = [r["score"] for r in rows_d.values()]
            lo, hi = min(scores), max(scores)
            span = max(hi - lo, 1e-9)
            norms[det] = {k: (r["score"] - lo) / span for k, r in rows_d.items()}
        all_pairs = set()
        for rows_d in detector_rows.values():
            all_pairs |= set(rows_d)
        combined = []
        for pair in all_pairs:
            parts = {det: norms[det][pair] for det in norms if pair in norms[det]}
            score = sum(parts.values()) / len(parts)
            combined.append({"group_concept": pair[0], "ring_concept": pair[1], "score": round(score, 4),
                             "detectors": {k: round(v, 4) for k, v in parts.items()}})
        combined.sort(key=lambda r: -r["score"])
        with open(outdir / "combined.jsonl", "w", encoding="utf-8", newline="\n") as fh:
            for r in combined:
                fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
        inclusion["combined_detectors"] = sorted(detector_rows)
        (outdir / "inclusion.json").write_text(json.dumps(inclusion, indent=1) + "\n", encoding="utf-8")
        print(f"    combined over {sorted(detector_rows)}: {len(combined)} pairs")
        print("    top 5 combined:")
        for r in combined[:5]:
            print(f"      {r['score']:.3f}  {r['group_concept']} <-> {r['ring_concept']}")
        print("    top 5 statement:")
        for r in rows[:5]:
            print(f"      {r['score']:.3f}  {r['group_concept']} <-> {r['ring_concept']}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
