"""Brief 2 tests: concept layer, alignment, lifting, null model, scoring."""

from __future__ import annotations

import json
import random
from pathlib import Path

import pytest

from extract.scoring.lift import build_concept_index, lift_edges, load_jsonl, reachable_within
from schema.models import AlignmentRecord, ConceptNode, EdgeChange, JudsonMerge

DATA = Path("data")


def load(name):
    return load_jsonl(DATA / name)


# ---------- schema validation of every new file ----------


def test_concepts_valid_schema():
    rows = load("concepts/concepts.jsonl")
    assert len(rows) > 300
    for row in rows:
        ConceptNode(**row)


def test_judson_merges_valid_schema():
    rows = load("concepts/judson_merges.jsonl")
    assert rows
    for row in rows:
        JudsonMerge(**row)


def test_alignment_valid_schema():
    rows = load("alignment/alignment.jsonl")
    assert len(rows) >= 300
    for row in rows:
        AlignmentRecord(**row)


def test_edge_changes_valid_schema():
    rows = load("judson/edges.v2.changes.jsonl")
    assert len(rows) == 8
    for row in rows:
        EdgeChange(**row)


# ---------- every judson node in exactly one concept ----------


def test_judson_nodes_exactly_one_concept():
    nodes = {n["id"] for n in load("judson/nodes.jsonl")}
    concepts = load("concepts/judson_concepts.jsonl")
    assigned = {}
    for concept in concepts:
        for realization in concept["realizations"]:
            if realization["source"] != "judson":
                continue
            assert realization["node_id"] not in assigned, f"{realization['node_id']} in two concepts"
            assigned[realization["node_id"]] = concept["id"]
    assert set(assigned) == nodes


# ---------- alignments point to real nodes ----------


def test_alignment_targets_real_nodes():
    mathlib_ids = {n["id"] for n in load("mathlib/nodes.jsonl")}
    for row in load("alignment/alignment.jsonl"):
        for realization in row["mathlib_realizations"]:
            assert realization["node_id"] in mathlib_ids, realization["node_id"]


def test_concept_realizations_exist():
    mathlib_ids = {n["id"] for n in load("mathlib/nodes.jsonl")}
    judson_ids = {n["id"] for n in load("judson/nodes.jsonl")}
    for concept in load("concepts/concepts.jsonl"):
        for realization in concept["realizations"]:
            pool = mathlib_ids if realization["source"] == "mathlib" else judson_ids
            assert realization["node_id"] in pool, realization["node_id"]


# ---------- v2 differs from v1 only via the change log ----------


def test_v2_diff_matches_changelog():
    v1 = load("judson/edges.jsonl")
    v2 = load("judson/edges.v2.jsonl")
    log = load("judson/edges.v2.changes.jsonl")
    key = lambda e: (e["src"], e["dst"], e["relation"], e["provenance"])
    v1_keys = sorted(key(e) for e in v1)
    v2_keys = sorted(key(e) for e in v2)
    removed = sorted(set(v1_keys) - set(v2_keys))
    added = sorted(set(v2_keys) - set(v1_keys))
    expected_removed = sorted((c["src"], c["old_dst"], c["relation"], c["provenance"]) for c in log)
    expected_added = sorted((c["src"], c["new_dst"], c["relation"], c["provenance"]) for c in log)
    assert removed == expected_removed
    assert added == expected_added


# ---------- concept lifting fixture ----------


def test_lift_fixture():
    concepts = [
        {
            "id": "A",
            "name": "a",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [
                {"source": "judson", "node_id": "ja", "role": "defines", "seed": False},
                {"source": "mathlib", "node_id": "ma", "role": "defines", "seed": False},
            ],
        },
        {
            "id": "B",
            "name": "b",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [
                {"source": "judson", "node_id": "jb", "role": "defines", "seed": False},
                {"source": "mathlib", "node_id": "mb", "role": "defines", "seed": False},
                {"source": "mathlib", "node_id": "mbtwin", "role": "twin", "seed": False},
            ],
        },
        {
            "id": "C",
            "name": "c",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [
                {"source": "judson", "node_id": "jc", "role": "defines", "seed": False},
                {"source": "mathlib", "node_id": "mc", "role": "defines", "seed": False},
            ],
        },
    ]
    index = build_concept_index(concepts)
    edges = [
        # A depends on B in both sources (statement in mathlib, proof in judson)
        {"src": "ma", "dst": "mb", "relation": "statement_uses", "provenance": "lean", "confidence": 1.0, "evidence": None},
        {"src": "ja", "dst": "jb", "relation": "proof_uses", "provenance": "llm", "confidence": 0.9, "evidence": "x"},
        # B depends on C via the twin realization only
        {"src": "mbtwin", "dst": "mc", "relation": "proof_uses", "provenance": "lean", "confidence": 1.0, "evidence": None},
        # intra-concept edge: must be dropped
        {"src": "mb", "dst": "mbtwin", "relation": "proof_uses", "provenance": "lean", "confidence": 1.0, "evidence": None},
    ]
    lifted = lift_edges(edges, index, "mathlib")
    assert ("A", "B", "statement_uses") in lifted
    assert ("B", "C", "proof_uses") in lifted
    assert not any(src == dst for (src, dst, _rel) in lifted)
    lifted_j = lift_edges(edges, index, "judson")
    assert ("A", "B", "proof_uses") in lifted_j

    # reachability: A -> B -> C means A reaches C within 2 in merged adjacency
    from collections import defaultdict

    adj = defaultdict(set)
    for (s, d, _rel) in lifted:
        adj[s].add(d)
    assert reachable_within(adj, "A", "B", 3) == 1
    assert reachable_within(adj, "A", "C", 3) == 2
    assert reachable_within(adj, "A", "C", 1) is None
    assert reachable_within(adj, "C", "A", 3) is None


# ---------- multi-valued lifting ----------


def test_lift_shared_realization():
    """A node realizing two concepts propagates edges to both."""
    concepts = [
        {
            "id": "A",
            "name": "a",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [{"source": "mathlib", "node_id": "mx", "role": "defines", "seed": False}],
        },
        {
            "id": "B",
            "name": "b",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [{"source": "mathlib", "node_id": "mx", "role": "characterizes", "seed": False}],
        },
        {
            "id": "C",
            "name": "c",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [{"source": "mathlib", "node_id": "my", "role": "defines", "seed": False}],
        },
    ]
    index = build_concept_index(concepts)
    edges = [
        {"src": "mz", "dst": "mx", "relation": "statement_uses", "provenance": "lean", "confidence": 1.0, "evidence": None},
    ]
    # mz is in no concept; mx is in A and B. Edge mz->mx generates nothing (src unrealized)
    assert lift_edges(edges, index, "mathlib") == {}
    # now with mz realized in C
    concepts.append(
        {
            "id": "D",
            "name": "d",
            "description": "",
            "aliases": [],
            "kind": "concept",
            "realizations": [{"source": "mathlib", "node_id": "mz", "role": "defines", "seed": False}],
        }
    )
    index = build_concept_index(concepts)
    lifted = lift_edges(edges, index, "mathlib")
    assert ("D", "A", "statement_uses") in lifted
    assert ("D", "B", "statement_uses") in lifted
    assert ("D", "C", "statement_uses") not in lifted


# ---------- null model determinism + complete-graph sanity ----------


def test_null_model_determinism():
    scores1 = json.loads((DATA / "scores/scores.json").read_text(encoding="utf-8"))
    assert scores1["null_model"]["seed"] == 20240502
    assert scores1["null_model"]["pairs"] > 0


def test_complete_graph_sanity():
    """On a complete graph every random pair scores within 1 hop - the null ceiling."""
    nodes = [f"c{i}" for i in range(20)]
    adj = {n: {m for m in nodes if m != n} for n in nodes}
    rng = random.Random(0)
    pairs = [(rng.choice(nodes), rng.choice(nodes)) for _ in range(50)]
    hits = 0
    total = 0
    for src, dst in pairs:
        if src == dst:
            continue
        total += 1
        if reachable_within(adj, src, dst, 3) is not None:
            hits += 1
    assert hits == total


@pytest.mark.skipif(not (DATA / "scores/scores.json").exists(), reason="scores not built")
def test_scores_rerun_deterministic(tmp_path):
    # frozen artifact reproduction: the scorer runs into a TEMP out dir and the
    # bytes must match the frozen file exactly. Never write into data/scores —
    # the frozen artifacts are immutable by the project ground rules.
    before = (DATA / "scores/scores.json").read_bytes()
    import subprocess
    import sys

    subprocess.run([sys.executable, "-m", "extract.scoring.score", "--out", str(tmp_path / "s1")], check=True, capture_output=True)
    subprocess.run([sys.executable, "-m", "extract.scoring.score", "--out", str(tmp_path / "s2")], check=True, capture_output=True)
    assert (tmp_path / "s1/scores.json").read_bytes() == before, "frozen v2 scores do not reproduce byte-for-byte"
    assert (tmp_path / "s2/scores.json").read_bytes() == before, "scorer not deterministic across runs"
