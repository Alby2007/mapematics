"""Export compact viewer datasets from the graph JSONL files.

The viewer renders in a browser, so size matters: edges use integer node
indices and interned relation/provenance codes. Output columns:

  nodes: [id, kind, name, statement, location, tier, flags, group]
    location: display string; group: module path (mathlib) or chapter (judson)
    tier: "" for judson nodes; flags: list of strings
  edges: [src_index, dst_index, relation_code, provenance_code, confidence, evidence]

Usage: .venv/Scripts/python -m extract.viewer_export
"""

from __future__ import annotations

import json
from pathlib import Path

RELATIONS = ["statement_uses", "proof_uses"]
PROVENANCE = ["lean", "xref", "llm"]


def load_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def location_string(node: dict) -> str:
    loc = node.get("location") or {}
    if "file" in loc and "line" in loc:
        return f"{loc['file']}:{loc['line']}"
    parts = [str(loc[key]) for key in ("chapter", "section") if loc.get(key)]
    if loc.get("file") and not parts:
        parts.append(str(loc["file"]))
    return " / ".join(parts)


def node_group(node: dict) -> str:
    loc = node.get("location") or {}
    if node.get("source") == "judson":
        return str(loc.get("chapter") or "")
    file = str(loc.get("file") or "")
    if file.endswith(".lean"):
        file = file[:-5]
    return file.replace("/", ".")


def export(nodes_path: Path, edges_path: Path, out_path: Path, source: str) -> dict:
    nodes = load_jsonl(nodes_path)
    edges = load_jsonl(edges_path)
    index = {node["id"]: i for i, node in enumerate(nodes)}

    node_rows = [
        [
            node["id"],
            node["kind"],
            node.get("name") or node["id"],
            node.get("statement") or "",
            location_string(node),
            node.get("tier") or "",
            node.get("flags") or [],
            node_group(node),
        ]
        for node in nodes
    ]

    skipped = 0
    edge_rows = []
    for edge in edges:
        s = index.get(edge["src"])
        d = index.get(edge["dst"])
        if s is None or d is None:
            skipped += 1
            continue
        edge_rows.append(
            [
                s,
                d,
                RELATIONS.index(edge["relation"]),
                PROVENANCE.index(edge["provenance"]),
                edge.get("confidence", 1.0),
                edge.get("evidence") or "",
            ]
        )

    payload = {
        "source": source,
        "relations": RELATIONS,
        "provenances": PROVENANCE,
        "nodeCols": ["id", "kind", "name", "statement", "location", "tier", "flags", "group"],
        "edgeCols": ["src", "dst", "relation", "provenance", "confidence", "evidence"],
        "nodes": node_rows,
        "edges": edge_rows,
    }
    text = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
    out_path.write_text(text, encoding="utf-8", newline="\n")
    return {
        "out": str(out_path),
        "nodes": len(node_rows),
        "edges": len(edge_rows),
        "skipped_edges": skipped,
        "bytes": len(text.encode("utf-8")),
    }


def main() -> int:
    out = []
    out.append(
        export(
            Path("data/mathlib/nodes.jsonl"),
            Path("data/mathlib/edges.jsonl"),
            Path("viewer/data/mathlib.json"),
            "mathlib",
        )
    )
    out.append(
        export(
            Path("data/judson/nodes.jsonl"),
            Path("data/judson/edges.jsonl"),
            Path("viewer/data/judson.json"),
            "judson",
        )
    )
    for row in out:
        print(json.dumps(row))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
