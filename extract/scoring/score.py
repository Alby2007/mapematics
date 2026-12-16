"""Part C scoring: compare the lifted Judson and mathlib concept graphs.

Metrics (per relation, statement/proof kept separate):
1. Judson -> mathlib: for each Judson concept edge A->B among aligned concepts,
   the shortest mathlib concept path A to B (1, 2, 3 hops or none).
2. mathlib -> Judson: for each direct mathlib concept edge among aligned
   concepts, whether Judson has the same concept edge.
3. Null model: same metrics for random pairs preserving source out-degree and
   target-earlier-in-book, fixed seed.
4. Breakdowns by relation, provenance, chapter, alignment label, confidence
   bucket, and v1 vs v2 edges.
"""

from __future__ import annotations

import argparse
import json
import random
from collections import defaultdict
from pathlib import Path

import yaml

from .lift import build_concept_index, lift_edges, load_jsonl, reachable_within

SEED = 20240502


def concept_order(concepts, judson_node_order, srckey="judson"):
    """Book order position of a concept = position of its earliest textbook realization."""
    order = {}
    for concept in concepts:
        positions = [
            judson_node_order[r["node_id"]]
            for r in concept["realizations"]
            if r["source"] == srckey and r["node_id"] in judson_node_order
        ]
        if positions:
            order[concept["id"]] = min(positions)
    return order


def confidence_bucket(value):
    if value >= 0.9:
        return "high(>=0.9)"
    if value >= 0.7:
        return "mid(0.7-0.9)"
    return "low(<0.7)"


def summarize_hops(rows, adj_key="merged"):
    total = len(rows)
    out = {"total": total}
    for k in (1, 2, 3):
        count = sum(1 for r in rows if r["hops"][adj_key] is not None and r["hops"][adj_key] <= k)
        out[f"within_{k}"] = count
        out[f"rate_{k}"] = round(count / total, 4) if total else None
    return out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--concepts", type=Path, default=Path("data/concepts/concepts.jsonl"))
    parser.add_argument("--alignment", type=Path, default=Path("data/alignment/alignment.jsonl"))
    parser.add_argument("--judson-edges-v1", type=Path, default=Path("data/judson/edges.jsonl"))
    parser.add_argument("--judson-edges-v2", type=Path, default=Path("data/judson/edges.v2.jsonl"))
    parser.add_argument("--mathlib-edges", type=Path, default=Path("data/mathlib/edges.jsonl"))
    parser.add_argument("--judson-nodes", type=Path, default=Path("data/judson/nodes.jsonl"))
    parser.add_argument("--out", type=Path, default=Path("data/scores"))
    parser.add_argument("--min-confidence", type=float, default=0.0,
                        help="only score concepts whose alignment confidence is at least this (v3 subsets)")
    parser.add_argument("--require-lean-verified", action="store_true",
                        help="only score concepts whose alignment is lean_verified (any verified level)")
    parser.add_argument("--require-lean-full", action="store_true",
                        help="only score concepts whose alignment is verified_full")
    parser.add_argument("--classifications", type=Path, default=None,
                        help="override the disagreement classification yaml (v3 uses its own copy)")
    parser.add_argument("--stratified-nulls", action="store_true",
        help="embed per-stratum/per-relation/per-variant nulls in the output (Brief 6 A4). "
             "Off by default so frozen pre-Brief-6 invocations reproduce byte for byte.")
    parser.add_argument("--source", default="judson",
                        help="textbook source key for edge lifting (judson or ernst)")
    args = parser.parse_args()

    concepts = load_jsonl(args.concepts)
    alignment = {a["judson_concept_id"]: a for a in load_jsonl(args.alignment)}
    judson_v1 = load_jsonl(args.judson_edges_v1)
    judson_v2 = load_jsonl(args.judson_edges_v2)
    judson_nodes = load_jsonl(args.judson_nodes)
    print("loading mathlib edges...", flush=True)
    mathlib_edges = load_jsonl(args.mathlib_edges)
    print(f"loaded {len(mathlib_edges)} mathlib edges", flush=True)

    judson_node_order = {n["id"]: i for i, n in enumerate(judson_nodes)}
    judson_node_by_id = {n["id"]: n for n in judson_nodes}
    srckey = args.source
    order = concept_order(concepts, judson_node_order, srckey)
    index = build_concept_index(concepts)

    def passes_subset_filter(cid: str) -> bool:
        rec = alignment.get(cid)
        if rec is None:
            return args.min_confidence <= 0.0 and not args.require_lean_verified
        if rec.get("confidence", 1.0) < args.min_confidence:
            return False
        if args.require_lean_verified and not (rec.get("lean_verified") or "").startswith("verified"):
            return False
        if args.require_lean_full and rec.get("lean_verified") != "verified_full":
            return False
        return True

    aligned = sorted(
        c["id"]
        for c in concepts
        if any(r["source"] == "mathlib" for r in c["realizations"])
        and any(r["source"] == srckey for r in c["realizations"])
        and passes_subset_filter(c["id"])
    )
    aligned_set = set(aligned)
    print(f"aligned concepts: {len(aligned)}", flush=True)

    # lift graphs
    lifted_mathlib = lift_edges(mathlib_edges, index, "mathlib")
    lifted_judson_v1 = lift_edges(judson_v1, index, srckey)
    lifted_judson_v2 = lift_edges(judson_v2, index, srckey)

    # per-relation adjacency for mathlib
    adj_mathlib = {"statement_uses": defaultdict(set), "proof_uses": defaultdict(set), "merged": defaultdict(set)}
    for (src, dst, relation) in lifted_mathlib:
        adj_mathlib[relation][src].add(dst)
        adj_mathlib["merged"][src].add(dst)
    adj_judson = {"statement_uses": defaultdict(set), "proof_uses": defaultdict(set)}
    for (src, dst, relation) in lifted_judson_v2:
        adj_judson[relation][src].add(dst)

    # --- metric 1: judson concept edges confirmed in mathlib ---
    def metric1(lifted_judson):
        rows = []
        for (src, dst, relation), backing in sorted(lifted_judson.items()):
            if src not in aligned_set or dst not in aligned_set:
                continue
            hops = {}
            for adj_key in ("statement_uses", "proof_uses", "merged"):
                hops[adj_key] = reachable_within(adj_mathlib[adj_key], src, dst, 3)
            max_conf = max((b.get("confidence", 1.0) for b in backing), default=1.0)
            provenance = "xref" if any(b["provenance"] == "xref" for b in backing) else "llm"
            src_node = backing[0]["src"]
            chapter = (judson_node_by_id.get(src_node, {}).get("location") or {}).get("chapter", "unknown")
            rows.append(
                {
                    "src": src,
                    "dst": dst,
                    "relation": relation,
                    "provenance": provenance,
                    "max_confidence": max_conf,
                    "chapter": chapter,
                    "src_label": alignment.get(src, {}).get("label", "none"),
                    "dst_label": alignment.get(dst, {}).get("label", "none"),
                    "hops": hops,
                    "n_backing": len(backing),
                }
            )
        return rows

    m1_v2 = metric1(lifted_judson_v2)
    m1_v1 = metric1(lifted_judson_v1)

    metric1_summary = {
        "per_relation": {
            relation: {
                adj_key: summarize_hops([r for r in m1_v2 if r["relation"] == relation], adj_key)
                for adj_key in ("statement_uses", "proof_uses")
            }
            for relation in ("statement_uses", "proof_uses")
        },
        "merged_adjacency": summarize_hops(m1_v2, "merged"),
        "v1_vs_v2": {
            "v1": summarize_hops(m1_v1, "merged"),
            "v2": summarize_hops(m1_v2, "merged"),
        },
    }

    # --- metric 2: mathlib direct edges recovered by judson ---
    m2_rows = []
    seen_pairs = set()
    for (src, dst, relation) in sorted(lifted_mathlib):
        if src not in aligned_set or dst not in aligned_set:
            continue
        if (src, dst, relation) in seen_pairs:
            continue
        seen_pairs.add((src, dst, relation))
        has = dst in adj_judson[relation].get(src, set())
        m2_rows.append({"src": src, "dst": dst, "relation": relation, "judson_has": has})
    m2_total = len(m2_rows)
    m2_hits = sum(1 for r in m2_rows if r["judson_has"])
    metric2_summary = {
        "total_mathlib_edges": m2_total,
        "judson_recovered": m2_hits,
        "rate": round(m2_hits / m2_total, 4) if m2_total else None,
        "per_relation": {
            relation: {
                "total": sum(1 for r in m2_rows if r["relation"] == relation),
                "recovered": sum(1 for r in m2_rows if r["relation"] == relation and r["judson_has"]),
                "rate": round(
                    sum(1 for r in m2_rows if r["relation"] == relation and r["judson_has"])
                    / max(1, sum(1 for r in m2_rows if r["relation"] == relation)),
                    4,
                ),
            }
            for relation in ("statement_uses", "proof_uses")
        },
    }

    # --- null model ---
    rng = random.Random(SEED)
    aligned_ordered = sorted((c for c in aligned if c in order), key=lambda c: order[c])

    def earlier_targets(src):
        return [c for c in aligned_ordered if order[c] < order.get(src, 0)]

    null_rows_v1 = []
    rng_v1 = random.Random(SEED + 7)
    for row in (m1_v1 if args.stratified_nulls else []):
        candidates = earlier_targets(row["src"])
        candidates = [c for c in candidates if c != row["dst"]]
        if not candidates:
            continue
        target = rng_v1.choice(candidates)
        hops = {}
        for adj_key in ("statement_uses", "proof_uses", "merged"):
            hops[adj_key] = reachable_within(adj_mathlib[adj_key], row["src"], target, 3)
        null_rows_v1.append({"src": row["src"], "dst": target, "relation": row["relation"], "hops": hops})
    null_v1_summary = summarize_hops(null_rows_v1, "merged")

    null_rows = []
    skipped = 0
    for row in m1_v2:
        candidates = earlier_targets(row["src"])
        candidates = [c for c in candidates if c != row["dst"]]
        if not candidates:
            skipped += 1
            continue
        target = rng.choice(candidates)
        hops = {}
        for adj_key in ("statement_uses", "proof_uses", "merged"):
            hops[adj_key] = reachable_within(adj_mathlib[adj_key], row["src"], target, 3)
        # copy the breakdown keys of the originating row: null rows stratify
        # 1:1 with the real rows they were drawn for (Brief 6 A4 — every rate
        # gets a null, including breakdown strata)
        null_rows.append({
            "src": row["src"], "dst": target, "relation": row["relation"], "hops": hops,
            "chapter": row.get("chapter"), "src_label": row.get("src_label"),
            "dst_label": row.get("dst_label"), "provenance": row.get("provenance"),
            "max_confidence": row.get("max_confidence"),
        })
    null_summary = {
        "seed": SEED,
        "pairs": len(null_rows),
        "skipped_no_earlier_target": skipped,
        "merged_adjacency": summarize_hops(null_rows, "merged"),
        "per_relation": {
            relation: {
                adj_key: summarize_hops([r for r in null_rows if r["relation"] == relation], adj_key)
                for adj_key in ("statement_uses", "proof_uses")
            }
            for relation in ("statement_uses", "proof_uses")
        },
    }

    if args.stratified_nulls:
        # nulls embedded per variant dict: every rate carries its null as a sibling
        metric1_summary["v1_vs_v2"]["v1"]["null"] = null_v1_summary
        metric1_summary["v1_vs_v2"]["v2"]["null"] = null_summary["merged_adjacency"]
        # headline rates carry their nulls as siblings too (Brief 6 A4)
        metric1_summary["merged_adjacency"]["null"] = null_summary["merged_adjacency"]
        for relation in ("statement_uses", "proof_uses"):
            for adj_key in ("statement_uses", "proof_uses"):
                metric1_summary["per_relation"][relation][adj_key]["null"] = (
                    null_summary["per_relation"].get(relation, {}).get(adj_key)
                )

    # null for metric 2: random aligned pairs, does judson have a direct edge
    # (relation-aware: the hit test uses the originating row's relation, and
    # per-relation nulls are stratified on it — Brief 6 A4)
    null2_hits = 0
    null2_total = 0
    null2_by_rel = defaultdict(lambda: [0, 0])
    rng2 = random.Random(SEED + 1)
    for row in m2_rows:
        candidates = earlier_targets(row["src"])
        if not candidates:
            continue
        target = rng2.choice(candidates)
        null2_total += 1
        null2_by_rel[row["relation"]][1] += 1
        if target in adj_judson[row["relation"]].get(row["src"], set()):
            null2_hits += 1
            null2_by_rel[row["relation"]][0] += 1
    metric2_summary["null"] = {
        "pairs": null2_total,
        "hits": null2_hits,
        "rate": round(null2_hits / null2_total, 4) if null2_total else None,
    }
    if args.stratified_nulls:
        for relation in ("statement_uses", "proof_uses"):
            hits_n, total_n = null2_by_rel.get(relation, [0, 0])
            if relation in metric2_summary["per_relation"]:
                metric2_summary["per_relation"][relation]["null"] = round(hits_n / total_n, 4) if total_n else None

    # --- breakdowns for metric 1 (merged adjacency, within 3 hops) ---
    def breakdown(rows, keyfn):
        groups = defaultdict(list)
        for row in rows:
            groups[keyfn(row)].append(row)
        result = {}
        for key, group in sorted(groups.items()):
            hits = sum(1 for r in group if r["hops"]["merged"] is not None and r["hops"]["merged"] <= 3)
            result[str(key)] = {"total": len(group), "within_3": hits, "rate": round(hits / len(group), 4)}
        return result

    def with_nulls(real, nulls, keyfn):
        out = breakdown(real, keyfn)
        null_groups = breakdown(nulls, keyfn)
        for key, rec in out.items():
            nrec = null_groups.get(key)
            rec["null"] = nrec["rate"] if nrec else None
        return out

    if args.stratified_nulls:
        breakdowns = {
            "by_relation": with_nulls(m1_v2, null_rows, lambda r: r["relation"]),
            "by_provenance": with_nulls(m1_v2, null_rows, lambda r: r["provenance"]),
            "by_chapter": with_nulls(m1_v2, null_rows, lambda r: r["chapter"]),
            "by_src_label": with_nulls(m1_v2, null_rows, lambda r: r["src_label"]),
            "by_dst_label": with_nulls(m1_v2, null_rows, lambda r: r["dst_label"]),
            "by_confidence": with_nulls(m1_v2, null_rows, lambda r: confidence_bucket(r["max_confidence"])),
        }
    else:
        breakdowns = {
            "by_relation": breakdown(m1_v2, lambda r: r["relation"]),
            "by_provenance": breakdown(m1_v2, lambda r: r["provenance"]),
            "by_chapter": breakdown(m1_v2, lambda r: r["chapter"]),
            "by_src_label": breakdown(m1_v2, lambda r: r["src_label"]),
            "by_dst_label": breakdown(m1_v2, lambda r: r["dst_label"]),
            "by_confidence": breakdown(m1_v2, lambda r: confidence_bucket(r["max_confidence"])),
        }

    # --- disagreement candidates ---
    unconfirmed = [r for r in m1_v2 if r["hops"]["merged"] is None]
    unconfirmed.sort(key=lambda r: (-r["max_confidence"], r["src"], r["dst"]))
    missing_in_judson = [r for r in m2_rows if not r["judson_has"]]

    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "metric1_edges.json").write_text(
        "\n".join(json.dumps(r, sort_keys=True) for r in m1_v2) + "\n", encoding="utf-8", newline="\n"
    )
    summary = {
        "aligned_concepts": len(aligned),
        "metric1": metric1_summary,
        "metric2": metric2_summary,
        "null_model": null_summary,
        "breakdowns": breakdowns,
        "counts": {
            "judson_concept_edges_v2": len(m1_v2),
            "judson_concept_edges_v1": len(m1_v1),
            "mathlib_concept_edges_aligned": m2_total,
            "unconfirmed_candidates": len(unconfirmed),
            "missing_in_judson_candidates": len(missing_in_judson),
        },
    }
    (args.out / "scores.json").write_text(json.dumps(summary, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    # mathlib-missing catalogue: dedupe by pair (relations merged), then
    # round-robin across source concepts for a diverse top 20
    pair_relations = defaultdict(set)
    for row in missing_in_judson:
        pair_relations[(row["src"], row["dst"])].add(row["relation"])
    by_src = defaultdict(list)
    for pair in sorted(pair_relations):
        by_src[pair[0]].append(pair)
    diverse = []
    srcs = sorted(by_src)
    index_per_src = defaultdict(int)
    while len(diverse) < 20 and len(diverse) < len(pair_relations):
        progressed = False
        for src in srcs:
            idx = index_per_src[src]
            if idx < len(by_src[src]) and len(diverse) < 20:
                diverse.append(by_src[src][idx])
                index_per_src[src] += 1
                progressed = True
        if not progressed:
            break
    candidates = {
        "judson_unconfirmed_top20": [
            {"src": r["src"], "dst": r["dst"], "relation": r["relation"], "confidence": r["max_confidence"], "chapter": r["chapter"]}
            for r in unconfirmed[:20]
        ],
        "mathlib_missing_top20": [
            {"src": s, "dst": d, "relations": sorted(pair_relations[(s, d)])}
            for (s, d) in diverse
        ],
    }
    # merge hand-written classifications into the final catalogue
    cls_path = args.classifications or (Path(__file__).resolve().parent / "disagreement_classification.yaml")
    classifications = yaml.safe_load(cls_path.read_text(encoding="utf-8"))
    cls_lookup = {}
    for section in ("judson_unconfirmed", "mathlib_missing"):
        for entry in classifications.get(section) or []:
            cls_lookup[tuple(entry["pair"])] = entry
    catalogue = {"judson_unconfirmed": [], "mathlib_missing": []}
    for r in candidates["judson_unconfirmed_top20"]:
        entry = cls_lookup.get((r["src"], r["dst"]), {})
        catalogue["judson_unconfirmed"].append({**r, "category": entry.get("category"), "evidence": entry.get("evidence")})
    for r in candidates["mathlib_missing_top20"]:
        entry = cls_lookup.get((r["src"], r["dst"]), {})
        catalogue["mathlib_missing"].append({**r, "category": entry.get("category"), "evidence": entry.get("evidence")})
    unclassified = [r for sec in catalogue.values() for r in sec if not r.get("category")]
    if unclassified:
        print(f"WARNING: {len(unclassified)} catalogue entries unclassified")
    (args.out / "disagreement_catalogue.json").write_text(json.dumps(catalogue, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

    (args.out / "disagreement_candidates.json").write_text(json.dumps(candidates, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"m1_edges": len(m1_v2), "m2_edges": m2_total, "null_pairs": len(null_rows)}, sort_keys=True))
    print("metric1 merged:", json.dumps(metric1_summary["merged_adjacency"]))
    print("null merged:", json.dumps(null_summary["merged_adjacency"]))
    print("metric2:", json.dumps({"rate": metric2_summary["rate"], "null": metric2_summary["null"]["rate"]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
