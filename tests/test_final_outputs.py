"""Validation tests over the final generated graph outputs."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from schema.validate import load_edges, load_nodes, validate_graph

ROOT = Path(__file__).resolve().parent.parent
MATHLIB = ROOT / "data" / "mathlib"
JUDSON = ROOT / "data" / "judson"
VENV_PY = ROOT / ".venv" / "Scripts" / "python.exe"
PY = str(VENV_PY) if VENV_PY.exists() else sys.executable


@pytest.fixture(scope="module")
def judson_graph():
    nodes = load_nodes(JUDSON / "nodes.jsonl")
    edges = load_edges(JUDSON / "edges.jsonl")
    return nodes, edges


def test_judson_final_graph_valid(judson_graph):
    nodes, edges = judson_graph
    assert validate_graph(nodes, edges) == []


def test_judson_xref_graph_valid(judson_graph):
    nodes, _ = judson_graph
    xref = load_edges(JUDSON / "edges.xref.jsonl")
    assert validate_graph(nodes, xref) == []


@pytest.mark.parametrize("variant", ["with_xrefs", "without_xrefs"])
def test_judson_llm_variant_valid(judson_graph, variant):
    nodes, _ = judson_graph
    llm = load_edges(JUDSON / f"edges.llm.{variant}.agent.SWE-2.1-Max.jsonl")
    assert validate_graph(nodes, llm) == []
    assert llm, "expected nonempty llm edge set"
    assert all(edge.provenance == "llm" for edge in llm)


def test_judson_llm_edges_backward_only(judson_graph):
    """Every llm edge must point to a strictly earlier node in book order."""

    nodes, edges = judson_graph
    order = {node.id: index for index, node in enumerate(nodes)}
    offenders = [
        (edge.src, edge.dst)
        for edge in edges
        if edge.provenance == "llm" and order[edge.dst] >= order[edge.src]
    ]
    assert offenders == []


def test_judson_llm_edge_count_and_confidence(judson_graph):
    _, edges = judson_graph
    llm = [edge for edge in edges if edge.provenance == "llm"]
    assert len(llm) == 693
    assert all(0.0 < edge.confidence <= 1.0 for edge in llm)
    assert all(edge.evidence for edge in llm)


def test_judson_expected_blocks_covered():
    nodes = load_nodes(JUDSON / "nodes.jsonl")
    theorem_like = [n for n in nodes if n.kind in {"theorem", "proposition", "lemma", "corollary"}]
    assert len(theorem_like) == 107
    llm = load_edges(JUDSON / "edges.llm.without_xrefs.agent.SWE-2.1-Max.jsonl")
    covered = {edge.src for edge in llm}
    uncovered = [n.id for n in theorem_like if n.id not in covered]
    # every theorem-like block except the book's first proposition has at least one edge
    assert sorted(uncovered) == ["groups-proposition-zn-equiv-classes"]


MATHLIB_DATA_PRESENT = (MATHLIB / "nodes.jsonl").exists() and (MATHLIB / "edges.jsonl").exists()
MATHLIB_RAW_PRESENT = (MATHLIB / "raw_environment.jsonl").exists() and (MATHLIB / "environment_names.jsonl").exists()
needs_mathlib_data = pytest.mark.skipif(not MATHLIB_DATA_PRESENT, reason="mathlib outputs not generated (gitignored); run the pipeline first")


@needs_mathlib_data
def test_mathlib_default_graph_valid():
    nodes = load_nodes(MATHLIB / "nodes.jsonl")
    edges = load_edges(MATHLIB / "edges.jsonl")
    assert validate_graph(nodes, edges) == []
    assert len(nodes) == 28676
    assert len(edges) == 713763


@needs_mathlib_data
def test_mathlib_full_graph_valid():
    nodes = load_nodes(MATHLIB / "nodes.full.jsonl")
    edges = load_edges(MATHLIB / "edges.full.jsonl")
    assert validate_graph(nodes, edges) == []
    assert len(nodes) == 45384
    assert len(edges) == 1227722


@needs_mathlib_data
def test_mathlib_sanity_nodes_present():
    nodes = load_nodes(MATHLIB / "nodes.jsonl")
    by_id = {node.id: node for node in nodes}
    # Brief sanity checks: Subgroup, QuotientGroup constructions, Lagrange's
    # theorem, first isomorphism theorem, Sylow, MulAction, orbit-stabiliser.
    # (`QuotientGroup` itself is a namespace in mathlib, not a declaration.)
    for expected in [
        "Subgroup",
        "Group",
        "Sylow",
        "MulAction",
        "QuotientGroup.Quotient.group",  # quotient group construction
        "QuotientGroup.quotientKerEquivRange",  # first isomorphism theorem
        "Subgroup.card_subgroup_dvd_card",  # Lagrange's theorem
        "MulAction.orbitEquivQuotientStabilizer",  # orbit-stabiliser
        "MulAction.card_orbit_mul_card_stabilizer_eq_card_group",
    ]:
        assert expected in by_id, f"missing sanity node {expected}"
    anchors = [n for n in nodes if n.tier == "anchor"]
    assert len(anchors) == 91


@needs_mathlib_data
def test_mathlib_relations_split():
    edges = load_edges(MATHLIB / "edges.full.jsonl")
    statements = sum(1 for e in edges if e.relation == "statement_uses")
    proofs = sum(1 for e in edges if e.relation == "proof_uses")
    assert statements == 490113
    assert proofs == 737609


def run_pipeline(args, cwd=ROOT):
    return subprocess.run([PY, *args], cwd=cwd, check=True, capture_output=True, text=True)


def test_judson_parse_deterministic(tmp_path):
    before_nodes = (JUDSON / "nodes.jsonl").read_bytes()
    before_xref = (JUDSON / "edges.xref.jsonl").read_bytes()
    run_pipeline(["-m", "extract.judson.parse_pretext"])
    assert (JUDSON / "nodes.jsonl").read_bytes() == before_nodes
    assert (JUDSON / "edges.xref.jsonl").read_bytes() == before_xref


@pytest.mark.parametrize("variant", ["with_xrefs", "without_xrefs"])
def test_judson_layer2_deterministic(variant):
    path = JUDSON / f"edges.llm.{variant}.agent.SWE-2.1-Max.jsonl"
    before = path.read_bytes()
    run_pipeline(["-m", "extract.judson.run_layer2", "--backend", "agent", "--input-variant", variant])
    assert path.read_bytes() == before


def test_judson_fixture_xref_edges():
    """Hand-checked xref edges for five theorem-like blocks (see test_judson_parser)."""

    xref = load_edges(JUDSON / "edges.xref.jsonl")
    pairs = {(e.src, e.dst, e.relation) for e in xref}
    assert ("actions-theorem-orbit", "cosets-theorem-lagrange", "proof_uses") in pairs
    assert ("sylow-theorem-second-sylow", "sylow-lemma-p-order", "proof_uses") in pairs
    assert ("sylow-theorem-second-sylow", "sylow-lemma-distinct-conjugates", "proof_uses") in pairs
    assert ("sylow-theorem-third-sylow", "sylow-lemma-distinct-conjugates", "proof_uses") in pairs
    assert ("sylow-theorem-pq-cyclic", "isomorph-theorem-z-pq", "proof_uses") in pairs


@pytest.mark.skipif(not MATHLIB_RAW_PRESENT, reason="mathlib raw extractor output not present")
def test_mathlib_postprocess_deterministic(tmp_path):
    import shutil

    snapshots = {}
    for name in ["nodes.jsonl", "edges.jsonl", "nodes.full.jsonl", "edges.full.jsonl"]:
        snapshots[name] = (MATHLIB / name).read_bytes()
    run_pipeline(["-m", "extract.mathlib.postprocess"])
    for name, before in snapshots.items():
        assert (MATHLIB / name).read_bytes() == before, f"{name} is not byte-identical after rerun"
