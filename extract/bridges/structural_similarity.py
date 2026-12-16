"""E2.2: graph-structural analogy detector — the most important of the three.

Ignores names and text completely. Compares each group-theory concept's position
in the group-theory concept graph with each ring-theory concept's position in the
ring-theory graph, using NEIGHBOURHOOD SIGNATURES (documented method choice):

  per node numeric features, all computed within its own discipline's graph:
    1. in_degree, out_degree (normalised by graph edge count)
    2. two-hop in/out reachable counts (normalised)
    3. mean in-degree of in-neighbours, mean out-degree of out-neighbours
    4. local clustering: edges among the node's neighbours / possible
    5. depth: longest shortest-path distance from any root (BFS layering)
    6. fraction of in-neighbours that are 'result' kind concepts (proof usage)
    7. fraction of out-neighbours that are 'result' kind concepts
    8. reverse-depth: longest shortest-path distance to any leaf
  features are z-normalised within each graph, then cosine similarity across.

Null model: degree-preserving randomisation of BOTH graphs (edge swaps
preserving exact in/out degree sequences), same features, same ranking —
repeated N times with fixed seeds. Reports mean null top-scores so the real
scores can be compared like-for-like. Deterministic: seed fixed by default.

Output: data/bridges/analogies_structural.jsonl  (ranked cross-field pairs)
        data/bridges/analogies_structural_null.json  (null distribution summary)

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.structural_similarity
"""

from __future__ import annotations

import json
import random
from collections import defaultdict, deque
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]

RING_CHAPTERS = ("rings", "poly", "domains")


def chapter_of_node(nid: str) -> str:
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def load_discipline_data():
    """Return concepts by discipline and the within-discipline concept edges."""
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_rings/judson_concepts.jsonl", encoding="utf-8") if l.strip()]

    # node -> concept index (judson realizations, any role)
    node_to_concept = {}
    concept_kind = {}
    concept_discipline = {}
    for c in concepts:
        concept_kind[c["id"]] = c.get("kind", "concept")
        chapters = set()
        for r in c.get("realizations", []):
            if r["source"] == "judson":
                node_to_concept.setdefault(r["node_id"], c["id"])
                if r["role"] == "defines":
                    chapters.add(chapter_of_node(r["node_id"]))
        if any(ch in RING_CHAPTERS for ch in chapters):
            concept_discipline[c["id"]] = "ring"
        elif chapters:
            concept_discipline[c["id"]] = "group"

    # lift judson node edges to concept level
    edges = [json.loads(l) for l in open(ROOT / "data/judson_rings/edges.jsonl", encoding="utf-8") if l.strip()]
    concept_edges = {"group": set(), "ring": set()}
    for e in edges:
        src_c = node_to_concept.get(e["src"])
        dst_c = node_to_concept.get(e["dst"])
        if not src_c or not dst_c or src_c == dst_c:
            continue
        sd = concept_discipline.get(src_c)
        dd = concept_discipline.get(dst_c)
        if sd == dd and sd in ("group", "ring"):
            concept_edges[sd].add((src_c, dst_c))

    nodes = {
        "group": sorted(c for c, d in concept_discipline.items() if d == "group"),
        "ring": sorted(c for c, d in concept_discipline.items() if d == "ring"),
    }
    return nodes, concept_edges, concept_kind


def adjacency(node_list, edge_set):
    idx = {n: i for i, n in enumerate(node_list)}
    n = len(node_list)
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for s, d in edge_set:
        if s in idx and d in idx:
            out_adj[idx[s]].add(idx[d])
            in_adj[idx[d]].add(idx[s])
    return idx, out_adj, in_adj


def features(node_list, edge_set, kind_lookup, kind_key):
    """Compute the documented neighbourhood-signature feature matrix."""
    idx, out_adj, in_adj = adjacency(node_list, edge_set)
    n = len(node_list)
    edges_total = max(sum(len(a) for a in out_adj), 1)

    # 2-hop counts
    twohop_out = []
    twohop_in = []
    for i in range(n):
        reach = set()
        for j in out_adj[i]:
            reach |= out_adj[j]
        reach.discard(i)
        twohop_out.append(len(reach))
        reach = set()
        for j in in_adj[i]:
            reach |= in_adj[j]
        reach.discard(i)
        twohop_in.append(len(reach))

    # depth from roots / to leaves by BFS layering
    def bfs_depth(adj, reverse=False):
        depth = [0] * n
        indeg = [0] * n
        for i in range(n):
            for j in adj[i]:
                indeg[j] += 1
        queue = deque(i for i in range(n) if indeg[i] == 0)
        seen = set(queue)
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                depth[v] = max(depth[v], depth[u] + 1)
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        return depth

    depth_out = bfs_depth(out_adj)
    depth_in = bfs_depth(in_adj)

    feats = []
    for i in range(n):
        nbrs = out_adj[i] | in_adj[i]
        links = 0
        possible = max(len(nbrs) * (len(nbrs) - 1), 1)
        for a in nbrs:
            for b in nbrs:
                if a != b and b in out_adj[a]:
                    links += 1
        clustering = links / possible
        mean_in_of_in = float(np.mean([len(in_adj[j]) for j in in_adj[i]])) if in_adj[i] else 0.0
        mean_out_of_out = float(np.mean([len(out_adj[j]) for j in out_adj[i]])) if out_adj[i] else 0.0
        frac_in_result = (
            sum(1 for j in in_adj[i] if kind_lookup.get(node_list[j]) == "result") / len(in_adj[i])
            if in_adj[i] else 0.0
        )
        frac_out_result = (
            sum(1 for j in out_adj[i] if kind_lookup.get(node_list[j]) == "result") / len(out_adj[i])
            if out_adj[i] else 0.0
        )
        feats.append([
            len(in_adj[i]) / edges_total,
            len(out_adj[i]) / edges_total,
            twohop_in[i] / n,
            twohop_out[i] / n,
            mean_in_of_in / edges_total,
            mean_out_of_out / edges_total,
            clustering,
            depth_out[i],
            depth_in[i],
            frac_in_result,
            frac_out_result,
        ])
    return np.array(feats, dtype=float)


def zscore(mat):
    mean = mat.mean(axis=0, keepdims=True)
    std = mat.std(axis=0, keepdims=True)
    std[std == 0] = 1.0
    return (mat - mean) / std


def cosine_pairs(gmat, rmat):
    gn = gmat / np.maximum(np.linalg.norm(gmat, axis=1, keepdims=True), 1e-12)
    rn = rmat / np.maximum(np.linalg.norm(rmat, axis=1, keepdims=True), 1e-12)
    return gn @ rn.T


def randomize_degree_preserving(node_list, edge_set, rng, swaps=None):
    """Edge-swap randomisation preserving exact in/out degree sequences."""
    idx = {n: i for i, n in enumerate(node_list)}
    edges = [(idx[s], idx[d]) for s, d in edge_set if s in idx and d in idx]
    edge_set_int = set(edges)
    n = len(node_list)
    swaps = swaps or 20 * max(len(edges), 1)
    for _ in range(swaps):
        if len(edge_set_int) < 2:
            break
        (a, b), (c, d) = rng.sample(sorted(edge_set_int), 2)
        if a == d or c == b or a == c or b == d:
            continue
        if (a, d) in edge_set_int or (c, b) in edge_set_int:
            continue
        edge_set_int.discard((a, b))
        edge_set_int.discard((c, d))
        edge_set_int.add((a, d))
        edge_set_int.add((c, b))
    back = {i: n_ for n_, i in idx.items()}
    return {(back[a], back[b]) for a, b in edge_set_int}


def compute_pair_scores(group_nodes, ring_nodes, g_edges, r_edges, kind):
    gf = zscore(features(group_nodes, g_edges, kind, "group"))
    rf = zscore(features(ring_nodes, r_edges, kind, "ring"))
    sims = cosine_pairs(gf, rf)
    return sims


def main() -> int:
    nodes, concept_edges, kind = load_discipline_data()
    group_nodes, ring_nodes = nodes["group"], nodes["ring"]
    g_edges, r_edges = concept_edges["group"], concept_edges["ring"]
    print(f"group graph: {len(group_nodes)} nodes, {len(g_edges)} edges")
    print(f"ring graph: {len(ring_nodes)} nodes, {len(r_edges)} edges")

    sims = compute_pair_scores(group_nodes, ring_nodes, g_edges, r_edges, kind)

    pairs = []
    for gi, gid in enumerate(group_nodes):
        for ri, rid in enumerate(ring_nodes):
            pairs.append({
                "group_concept": gid,
                "ring_concept": rid,
                "score": round(float(sims[gi, ri]), 4),
            })
    pairs.sort(key=lambda p: -p["score"])

    out = ROOT / "data/bridges/analogies_structural.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for p in pairs:
            fh.write(json.dumps(p, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(pairs)} pairs; top 10:")
    for p in pairs[:10]:
        print(f"  {p['score']:.3f}  {p['group_concept']} <-> {p['ring_concept']}")

    # null model: degree-preserving randomisation of both graphs, fixed seeds
    rng = random.Random(20241215)
    null_top1, null_top10mean = [], []
    n_trials = 25
    for trial in range(n_trials):
        g_rand = randomize_degree_preserving(group_nodes, g_edges, rng)
        r_rand = randomize_degree_preserving(ring_nodes, r_edges, rng)
        null_sims = compute_pair_scores(group_nodes, ring_nodes, g_rand, r_rand, kind)
        flat = np.sort(null_sims.flatten())[::-1]
        null_top1.append(float(flat[0]))
        null_top10mean.append(float(flat[:10].mean()))
    null_summary = {
        "trials": n_trials,
        "seed": 20241215,
        "method": "edge swaps preserving exact in/out degree sequences of both graphs",
        "null_top1_mean": round(float(np.mean(null_top1)), 4),
        "null_top1_max": round(float(np.max(null_top1)), 4),
        "null_top10_mean_of_means": round(float(np.mean(null_top10mean)), 4),
        "real_top1": pairs[0]["score"] if pairs else None,
        "real_top10_mean": round(float(np.mean([p["score"] for p in pairs[:10]])), 4) if pairs else None,
    }
    with open(ROOT / "data/bridges/analogies_structural_null.json", "w", encoding="utf-8") as fh:
        json.dump(null_summary, fh, indent=1)
        fh.write("\n")
    print("null summary:", json.dumps(null_summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
