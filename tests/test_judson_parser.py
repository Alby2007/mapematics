"""Tests for the Judson layer-1 PreTeXt parser."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from extract.judson.parse_pretext import parse
from schema.validate import load_edges, load_nodes, validate_graph


@pytest.fixture(scope="module")
def parsed(tmp_path_factory: pytest.TempPathFactory) -> Path:
    out = tmp_path_factory.mktemp("judson-parsed")
    parse(Path("sources/aata"), out)
    return out


def test_parser_outputs_valid_graph(parsed: Path) -> None:
    nodes = load_nodes(parsed / "nodes.jsonl")
    edges = load_edges(parsed / "edges.xref.jsonl")
    assert validate_graph(nodes, edges) == []
    assert len(nodes) == 373
    assert sum(node.kind == "term" for node in nodes) == 159
    assert sum(node.kind in {"definition", "theorem", "proposition", "lemma", "corollary"} for node in nodes) == 107


def test_hand_checked_xref_fixture(parsed: Path) -> None:
    edges = [edge.model_dump(mode="json", exclude_none=True) for edge in load_edges(parsed / "edges.xref.jsonl")]
    actual = {(edge["src"], edge["dst"], edge["relation"]) for edge in edges}
    expected = {
        ("cyclic-theorem-cyclic-orders", "cyclic-proposition-subgrp-order", "proof_uses"),
        ("permute-theorem-even-and-odd", "permute-lemma-identity-even-trans", "proof_uses"),
        ("cosets-theorem-eulers_theorem", "cosets-theorem-theorem-11", "proof_uses"),
        ("normal-theorem-an-simple", "normal-lemma-2-normal-3cycle", "proof_uses"),
        ("normal-theorem-an-simple", "normal-lemma-3-normal-3cycle", "proof_uses"),
        ("sylow-theorem-second-sylow", "sylow-lemma-p-order", "proof_uses"),
        ("sylow-theorem-second-sylow", "sylow-lemma-distinct-conjugates", "proof_uses"),
    }
    assert expected <= actual


def test_parser_is_deterministic(parsed: Path, tmp_path: Path) -> None:
    second = tmp_path / "second"
    parse(Path("sources/aata"), second)
    for filename in ["nodes.jsonl", "edges.xref.jsonl", "parsed_blocks.json", "parse_metadata.json"]:
        assert (parsed / filename).read_bytes() == (second / filename).read_bytes()


def test_theorem_inputs_have_xref_variants(parsed: Path) -> None:
    payload = json.loads((parsed / "parsed_blocks.json").read_text(encoding="utf-8"))
    theorem_like = [record for record in payload["records"] if record["theorem_like"]]
    assert theorem_like
    assert all("with_xrefs" in record["input"] and "without_xrefs" in record["input"] for record in theorem_like)
    assert any(
        "[xref:" in record["input"]["with_xrefs"]["proof"]
        and "[xref:" not in record["input"]["without_xrefs"]["proof"]
        for record in theorem_like
    )
