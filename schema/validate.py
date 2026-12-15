"""Validate Math Atlas JSONL graph files."""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

from pydantic import ValidationError

from .models import Edge, Node


def read_jsonl(path: Path) -> list[dict]:
    rows: list[dict] = []
    with path.open("r", encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, start=1):
            if not line.strip():
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(f"{path}:{line_number}: invalid JSON: {exc}") from exc
    return rows


def load_nodes(path: Path) -> list[Node]:
    nodes: list[Node] = []
    for index, row in enumerate(read_jsonl(path), start=1):
        try:
            nodes.append(Node.model_validate(row))
        except ValidationError as exc:
            raise ValueError(f"{path}:{index}: invalid node: {exc}") from exc
    return nodes


def load_edges(path: Path) -> list[Edge]:
    edges: list[Edge] = []
    for index, row in enumerate(read_jsonl(path), start=1):
        try:
            edges.append(Edge.model_validate(row))
        except ValidationError as exc:
            raise ValueError(f"{path}:{index}: invalid edge: {exc}") from exc
    return edges


def validate_graph(nodes: list[Node], edges: list[Edge]) -> list[str]:
    """Return validation errors beyond per-row schema validation."""

    errors: list[str] = []
    ids = [node.id for node in nodes]
    duplicate_ids = sorted(node_id for node_id, count in Counter(ids).items() if count > 1)
    for node_id in duplicate_ids:
        errors.append(f"duplicate node id: {node_id}")

    id_set = set(ids)
    order = {node_id: index for index, node_id in enumerate(ids)}
    node_by_id = {node.id: node for node in nodes}

    seen_edges: Counter[tuple[str, str, str, str]] = Counter()
    for edge in edges:
        if edge.src not in id_set:
            errors.append(f"dangling edge src: {edge.src}")
        if edge.dst not in id_set:
            errors.append(f"dangling edge dst: {edge.dst}")
        key = (edge.src, edge.dst, edge.relation, edge.provenance)
        seen_edges[key] += 1
        if edge.src in node_by_id and node_by_id[edge.src].kind == "boundary":
            errors.append(f"boundary node has outgoing edge: {edge.src}")
        if (
            edge.provenance == "llm"
            and edge.src in order
            and edge.dst in order
            and node_by_id[edge.src].source == "judson"
            and order[edge.dst] >= order[edge.src]
        ):
            errors.append(f"judson llm edge does not point backwards: {edge.src} -> {edge.dst}")

    for (src, dst, relation, provenance), count in sorted(seen_edges.items()):
        if count > 1:
            errors.append(
                f"duplicate edge ({src}, {dst}, {relation}, {provenance}) x{count}"
            )
    return errors


def validate_files(nodes_path: Path, edges_path: Path) -> list[str]:
    nodes = load_nodes(nodes_path)
    edges = load_edges(edges_path)
    return validate_graph(nodes, edges)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("nodes", type=Path)
    parser.add_argument("edges", type=Path)
    args = parser.parse_args(argv)
    errors = validate_files(args.nodes, args.edges)
    if errors:
        for error in errors:
            print(f"ERROR: {error}", file=sys.stderr)
        return 1
    print(f"valid: {args.nodes} + {args.edges}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
