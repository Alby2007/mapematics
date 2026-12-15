"""Generate mathlib candidates for each Judson concept.

Three sources, merged and ranked:
1. lexical: token overlap between concept name/aliases and declaration names
   (CamelCase / snake_case / dot.split aware), weighted by tier
2. yaml seeds: seed concepts whose topic words overlap
3. neighbour-following: mathlib out-edge targets of realizations of aligned
   neighbour concepts in the Judson concept graph (requires alignment input;
   pass --alignment for the second enrichment pass)

Output: data/alignment/candidates.jsonl, one row per judson concept with the
top candidates (id, kind, tier, statement snippet, score, why).
"""

from __future__ import annotations

import argparse
import json
import re
from collections import defaultdict
from pathlib import Path

STOP = {"of", "a", "an", "the", "in", "on", "and", "or", "as", "by", "is", "to", "n", "x", "g", "s"}


def tokenize(text: str) -> set[str]:
    text = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", text)
    parts = re.split(r"[^A-Za-z0-9]+", text)
    tokens = set()
    for part in parts:
        for sub in part.split("_"):
            sub = sub.lower()
            if len(sub) > 1 and sub not in STOP:
                tokens.add(sub)
    return tokens


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--judson-concepts", type=Path, default=Path("data/concepts/judson_concepts.jsonl"))
    parser.add_argument("--seeds", type=Path, default=Path("data/concepts/mathlib_seed_concepts.jsonl"))
    parser.add_argument("--mathlib-nodes", type=Path, default=Path("data/mathlib/nodes.jsonl"))
    parser.add_argument("--mathlib-edges", type=Path, default=Path("data/mathlib/edges.jsonl"))
    parser.add_argument("--judson-edges", type=Path, default=Path("data/judson/edges.v2.jsonl"))
    parser.add_argument("--alignment", type=Path, default=None)
    parser.add_argument("--out", type=Path, default=Path("data/alignment/candidates.jsonl"))
    parser.add_argument("--top", type=int, default=12)
    args = parser.parse_args()

    judson_concepts = load_jsonl(args.judson_concepts)
    seeds = load_jsonl(args.seeds)
    nodes = {n["id"]: n for n in load_jsonl(args.mathlib_nodes)}
    print(f"mathlib nodes: {len(nodes)}", flush=True)

    # lexical index over mathlib declarations
    tier_weight = {"anchor": 3.0, "documented": 1.5, "other": 1.0}
    node_tokens = {}
    for node_id, node in nodes.items():
        if node["kind"] == "boundary":
            continue
        node_tokens[node_id] = tokenize(node_id.replace(".", " ") + " " + node["name"])

    seed_tokens = {}
    for seed in seeds:
        seed_tokens[seed["id"]] = tokenize(seed["name"] + " " + seed["description"])

    # neighbour-following data
    neighbour_candidates: dict[str, dict[str, float]] = defaultdict(dict)
    if args.alignment and args.alignment.exists():
        alignments = {a["judson_concept_id"]: a for a in load_jsonl(args.alignment)}
        judson_edges = load_jsonl(args.judson_edges)
        mathlib_out: dict[str, set[str]] = defaultdict(set)
        for edge in load_jsonl(args.mathlib_edges):
            mathlib_out[edge["src"]].add(edge["dst"])
        # map judson node -> concept
        node_to_concept = {}
        for concept in judson_concepts:
            for realization in concept["realizations"]:
                node_to_concept[realization["node_id"]] = concept["id"]
        # for each aligned concept, propagate along judson edges: if concept C
        # depends on aligned concept D, then C's candidates include out-edge
        # targets of D's mathlib realizations
        concept_deps: dict[str, set[str]] = defaultdict(set)
        for edge in judson_edges:
            src_c = node_to_concept.get(edge["src"])
            dst_c = node_to_concept.get(edge["dst"])
            if src_c and dst_c and src_c != dst_c:
                concept_deps[src_c].add(dst_c)
        for concept_id, deps in concept_deps.items():
            for dep in deps:
                alignment = alignments.get(dep)
                if not alignment:
                    continue
                for realization in alignment.get("mathlib_realizations", []):
                    for target in mathlib_out.get(realization["node_id"], ()):  # noqa: B007
                        if target in nodes and nodes[target]["kind"] != "boundary":
                            neighbour_candidates[concept_id][target] = 2.0

    # inverted index: token -> node ids containing it
    inverted: dict[str, list[str]] = defaultdict(list)
    for node_id, toks in node_tokens.items():
        for tok in toks:
            inverted[tok].append(node_id)

    rows = []
    for concept in sorted(judson_concepts, key=lambda c: c["id"]):
        concept_tokens = tokenize(concept["name"] + " " + " ".join(concept.get("aliases", [])))
        scores: dict[str, float] = {}
        why: dict[str, list[str]] = defaultdict(list)
        if concept_tokens:
            matched: dict[str, set[str]] = defaultdict(set)
            for tok in concept_tokens:
                for node_id in inverted.get(tok, ()):
                    matched[node_id].add(tok)
            for node_id, overlap in matched.items():
                score = len(overlap) * tier_weight.get(nodes[node_id].get("tier"), 1.0)
                # penalize very generic single-token matches
                if len(overlap) == 1 and len(concept_tokens) > 1:
                    score *= 0.4
                scores[node_id] = scores.get(node_id, 0) + score
                why[node_id].append("lexical:" + ",".join(sorted(overlap)))
        for seed_id, toks in seed_tokens.items():
            overlap = concept_tokens & toks
            if overlap and len(overlap) >= 1:
                seed = next(s for s in seeds if s["id"] == seed_id)
                for realization in seed["realizations"]:
                    if realization["node_id"] in nodes and nodes[realization["node_id"]]["kind"] != "boundary":
                        scores[realization["node_id"]] = scores.get(realization["node_id"], 0) + 2.5 * len(overlap)
                        why[realization["node_id"]].append(f"seed:{seed_id}")
        for node_id, score in neighbour_candidates.get(concept["id"], {}).items():
            scores[node_id] = scores.get(node_id, 0) + score
            why[node_id].append("neighbour")

        top = sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))[: args.top]
        rows.append(
            {
                "judson_concept_id": concept["id"],
                "concept_name": concept["name"],
                "candidates": [
                    {
                        "node_id": node_id,
                        "score": round(score, 2),
                        "why": why[node_id],
                        "kind": nodes[node_id]["kind"],
                        "tier": nodes[node_id].get("tier"),
                        "statement": (nodes[node_id].get("statement") or "")[:160],
                    }
                    for node_id, score in top
                ],
            }
        )

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print(json.dumps({"concepts": len(rows), "with_candidates": sum(1 for r in rows if r["candidates"])}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
