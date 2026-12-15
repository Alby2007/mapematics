"""Layer-1 structural parser for the pinned Judson PreTeXt source."""

from __future__ import annotations

import argparse
import json
import re
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path
from typing import Any, Literal

from schema.models import Edge, Node

XML_ID = "{http://www.w3.org/XML/1998/namespace}id"
BLOCK_KINDS = ("definition", "theorem", "proposition", "lemma", "corollary", "example")
THEOREM_LIKE_KINDS = ("definition", "theorem", "proposition", "lemma", "corollary")
CHAPTERS = [
    ("groups", "Groups"),
    ("cyclic", "Cyclic Groups"),
    ("permute", "Permutation Groups"),
    ("cosets", "Cosets and Lagrange's Theorem"),
    ("isomorph", "Isomorphisms"),
    ("normal", "Normal Subgroups and Factor Groups"),
    ("homomorph", "Homomorphisms"),
    ("matrix", "Groups of Symmetries"),
    ("struct", "The Structure of Groups"),
    ("actions", "Group Actions"),
    ("sylow", "The Sylow Theorems"),
]

XrefMode = Literal["display", "preserve", "strip"]


def local_tag(tag: str) -> str:
    return tag.rsplit("}", 1)[-1]


def normalize_ws(text: str) -> str:
    text = re.sub(r"\s+", " ", text)
    text = re.sub(r"\s+([,.;:!?])", r"\1", text)
    return text.strip()


def direct_children(element: ET.Element, name: str) -> list[ET.Element]:
    return [child for child in element if local_tag(child.tag) == name]


def direct_child(element: ET.Element, name: str) -> ET.Element | None:
    children = direct_children(element, name)
    return children[0] if children else None


def flatten(element: ET.Element, xref_mode: XrefMode = "display") -> str:
    """Flatten a PreTeXt fragment to compact text.

    ``preserve`` keeps xref identities as ``[xref:target]``; ``strip`` removes
    those identities for the layer-2 self-check; ``display`` is human-readable.
    """

    parts: list[str] = []

    def inline_math(node: ET.Element) -> str:
        return normalize_ws("".join(node.itertext()))

    def emit(node: ET.Element) -> None:
        tag = local_tag(node.tag)
        if tag in {"m", "mrow"}:
            parts.append(f"${inline_math(node)}$")
        elif tag == "xref":
            target = node.attrib.get("ref", "")
            custom = normalize_ws("".join(node.itertext()))
            if xref_mode == "preserve":
                parts.append(f"[xref:{target}]")
            elif xref_mode == "strip":
                parts.append("[reference omitted]")
            else:
                parts.append(custom or "the referenced result")
        elif tag in {"latex-image", "image"}:
            parts.append("[image]")
        elif tag == "sage":
            parts.append("[Sage computation]")
        else:
            walk(node)

    def walk(node: ET.Element) -> None:
        if node.text:
            parts.append(node.text)
        for child in node:
            emit(child)
            if child.tail:
                parts.append(child.tail)

    walk(element)
    return normalize_ws("".join(parts))


def xref_targets(element: ET.Element | None) -> list[str]:
    if element is None:
        return []
    return [
        x.attrib["ref"]
        for x in element.iter()
        if local_tag(x.tag) == "xref" and "ref" in x.attrib
    ]


def unique_preserving_order(values: list[str]) -> list[str]:
    seen: set[str] = set()
    result: list[str] = []
    for value in values:
        if value not in seen:
            seen.add(value)
            result.append(value)
    return result


def slugify(text: str) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug or "term"


def nearest_ancestor(
    parent: dict[ET.Element, ET.Element], element: ET.Element, tags: set[str]
) -> ET.Element | None:
    current = parent.get(element)
    while current is not None:
        if local_tag(current.tag) in tags:
            return current
        current = parent.get(current)
    return None


def element_xml_id(element: ET.Element | None) -> str | None:
    if element is None:
        return None
    return element.attrib.get(XML_ID)


def join_flattened(regions: list[ET.Element], mode: XrefMode) -> str:
    return normalize_ws(" ".join(part for region in regions if (part := flatten(region, mode))))


def parse_chapter(
    path: Path, chapter: str, chapter_title: str, start_order: int
) -> tuple[list[dict[str, Any]], int]:
    root = ET.parse(path).getroot()
    parent = {child: node for node in root.iter() for child in node}
    records: list[dict[str, Any]] = []
    block_ordinals: defaultdict[str, int] = defaultdict(int)
    term_ids: defaultdict[str, int] = defaultdict(int)
    order = start_order

    for element in root.iter():
        tag = local_tag(element.tag)
        if tag not in BLOCK_KINDS and tag != "term":
            continue

        section_node = nearest_ancestor(parent, element, {"section", "subsection"})
        section = element_xml_id(section_node) or chapter

        if tag in BLOCK_KINDS:
            block_ordinals[tag] += 1
            ordinal = block_ordinals[tag]
            xml_id = element.attrib.get(XML_ID)
            generated = xml_id is None
            node_id = xml_id or f"judson-{chapter}-{tag}-{ordinal}"
            title_node = direct_child(element, "title")
            title = flatten(title_node) if title_node is not None else ""
            name = title or f"{chapter_title}: {tag} {ordinal}"

            statement_node = direct_child(element, "statement")
            if statement_node is not None:
                statement_regions = [statement_node]
            else:
                statement_regions = [
                    child
                    for child in element
                    if local_tag(child.tag) not in {"title", "proof"}
                ]
            proof_nodes = direct_children(element, "proof")

            statement_refs = unique_preserving_order(
                [ref for region in statement_regions for ref in xref_targets(region)]
            )
            proof_refs = unique_preserving_order(
                [ref for region in proof_nodes for ref in xref_targets(region)]
            )
            flags = ["generated_id"] if generated else []
            records.append(
                {
                    "order": order,
                    "id": node_id,
                    "kind": tag,
                    "name": name,
                    "statement": join_flattened(statement_regions, "display"),
                    "chapter": chapter,
                    "chapter_title": chapter_title,
                    "section": section,
                    "file": f"src/{chapter}.xml",
                    "flags": flags,
                    "is_block": True,
                    "theorem_like": tag in THEOREM_LIKE_KINDS,
                    "input": {
                        "with_xrefs": {
                            "statement": join_flattened(statement_regions, "preserve"),
                            "proof": join_flattened(proof_nodes, "preserve"),
                        },
                        "without_xrefs": {
                            "statement": join_flattened(statement_regions, "strip"),
                            "proof": join_flattened(proof_nodes, "strip"),
                        },
                    },
                    "proof": join_flattened(proof_nodes, "display"),
                    "xrefs": {"statement": statement_refs, "proof": proof_refs},
                }
            )
            order += 1

        elif tag == "term":
            term_text = normalize_ws("".join(element.itertext()))
            xml_id = element.attrib.get(XML_ID)
            base_slug = slugify(term_text)
            term_ids[base_slug] += 1
            occurrence = term_ids[base_slug]
            generated = xml_id is None
            if xml_id:
                node_id = xml_id
            else:
                node_id = f"term-{chapter}-{base_slug}"
                if occurrence > 1:
                    node_id = f"{node_id}-{occurrence}"
            containing_block = nearest_ancestor(parent, element, set(BLOCK_KINDS))
            containing_id = element_xml_id(containing_block)
            paragraph = nearest_ancestor(parent, element, {"p"})
            term_statement = flatten(paragraph, "display") if paragraph is not None else term_text
            flags = ["inline_term"]
            if generated:
                flags.append("generated_id")
            flags.append(f"defined_in:{containing_id or section}")
            records.append(
                {
                    "order": order,
                    "id": node_id,
                    "kind": "term",
                    "name": term_text,
                    "statement": term_statement,
                    "chapter": chapter,
                    "chapter_title": chapter_title,
                    "section": section,
                    "file": f"src/{chapter}.xml",
                    "flags": flags,
                    "is_block": False,
                    "theorem_like": False,
                    "input": {
                        "with_xrefs": {"statement": "", "proof": ""},
                        "without_xrefs": {"statement": "", "proof": ""},
                    },
                    "proof": "",
                    "xrefs": {"statement": [], "proof": []},
                }
            )
            order += 1

    return records, order


def node_from_record(record: dict[str, Any]) -> Node:
    return Node.model_validate(
        {
            "id": record["id"],
            "source": "judson",
            "kind": record["kind"],
            "name": record["name"],
            "statement": record["statement"],
            "location": {
                "file": record["file"],
                "chapter": record["chapter"],
                "section": record["section"],
            },
            "flags": sorted(set(record["flags"])),
        }
    )


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")


def parse(source_dir: Path, output_dir: Path, chapters: list[tuple[str, str]] | None = None) -> dict[str, Any]:
    records: list[dict[str, Any]] = []
    order = 0
    for chapter, title in (chapters or CHAPTERS):
        chapter_records, order = parse_chapter(source_dir / "src" / f"{chapter}.xml", chapter, title, order)
        records.extend(chapter_records)

    block_ids = {record["id"] for record in records if record["is_block"]}
    order_by_id = {record["id"]: record["order"] for record in records}
    edges: list[Edge] = []
    skipped_xrefs: list[dict[str, str]] = []
    seen: set[tuple[str, str, str]] = set()
    for record in records:
        if not record["is_block"]:
            continue
        for relation, key in [("statement_uses", "statement"), ("proof_uses", "proof")]:
            for target in record["xrefs"][key]:
                if target not in block_ids:
                    skipped_xrefs.append({"src": record["id"], "dst": target, "relation": relation})
                    continue
                edge_key = (record["id"], target, relation)
                if edge_key in seen:
                    continue
                seen.add(edge_key)
                edges.append(
                    Edge(
                        src=record["id"],
                        dst=target,
                        relation=relation,  # type: ignore[arg-type]
                        provenance="xref",
                        confidence=1.0,
                    )
                )

    edges.sort(key=lambda edge: (order_by_id[edge.src], edge.relation, order_by_id[edge.dst], edge.dst))
    nodes = [node_from_record(record) for record in sorted(records, key=lambda row: row["order"])]

    output_dir.mkdir(parents=True, exist_ok=True)
    write_jsonl(output_dir / "nodes.jsonl", [node.model_dump(mode="json", exclude_none=True) for node in nodes])
    write_jsonl(output_dir / "edges.xref.jsonl", [edge.model_dump(mode="json", exclude_none=True) for edge in edges])

    internal = {
        "chapters": [{"id": chapter, "title": title} for chapter, title in (chapters or CHAPTERS)],
        "records": sorted(records, key=lambda row: row["order"]),
    }
    (output_dir / "parsed_blocks.json").write_text(
        json.dumps(internal, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    metadata = {
        "node_count": len(nodes),
        "block_count": sum(1 for record in records if record["is_block"]),
        "theorem_like_count": sum(1 for record in records if record["theorem_like"]),
        "term_count": sum(1 for record in records if record["kind"] == "term"),
        "xref_edge_count": len(edges),
        "skipped_xrefs": skipped_xrefs,
    }
    (output_dir / "parse_metadata.json").write_text(
        json.dumps(metadata, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return metadata


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, default=Path("sources/aata"))
    parser.add_argument("--out", type=Path, default=Path("data/judson"))
    args = parser.parse_args(argv)
    metadata = parse(args.source, args.out)
    print(
        "judson layer 1: "
        f"{metadata['node_count']} nodes, {metadata['xref_edge_count']} xref edges, "
        f"{len(metadata['skipped_xrefs'])} non-block/unresolved xrefs skipped"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
