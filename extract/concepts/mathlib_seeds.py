"""Build yaml-seeded mathlib concept stubs.

Seeds come from the human-written undergrad.yaml / overview.yaml anchors:
every resolved entry whose topic path mentions 'group' and whose declaration
is a node in the mathlib graph (in-scope or boundary) seeds a concept.
Entries sharing a slug or a declaration merge into one concept.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

from schema.models import ConceptNode, Realization

RESULT_KINDS = {"theorem", "lemma", "proposition", "corollary"}


def slugify(text: str) -> str:
    text = text.lower()
    text = re.sub(r"[^a-z0-9]+", "-", text)
    return text.strip("-") or "unnamed"


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--resolution", type=Path, default=Path("data/mathlib/yaml_resolution.json"))
    parser.add_argument("--nodes", type=Path, default=Path("data/mathlib/nodes.jsonl"))
    parser.add_argument("--out", type=Path, default=Path("data/concepts/mathlib_seed_concepts.jsonl"))
    parser.add_argument("--topic-keywords", default="group",
        help="comma-separated lowercase keywords; a topic matches if any keyword appears in it")
    parser.add_argument("--id-prefix", default="",
        help="prefix for seed concept ids (fields build uses 'ml-' to namespace them)")
    args = parser.parse_args()
    keywords = tuple(k.strip() for k in args.topic_keywords.split(",") if k.strip())

    resolution = json.loads(args.resolution.read_text(encoding="utf-8"))
    nodes = {n["id"]: n for n in load_jsonl(args.nodes)}

    concepts: dict[str, dict] = {}
    skipped = {"unresolved": 0, "not_group_topic": 0, "not_in_graph": 0}
    for entry in resolution:
        if entry["status"] != "resolved":
            skipped["unresolved"] += 1
            continue
        if not any(k in entry["topic"].lower() for k in keywords):
            skipped["not_group_topic"] += 1
            continue
        node = nodes.get(entry["value"])
        if node is None:
            skipped["not_in_graph"] += 1
            continue
        leaf = entry["topic"].split(">")[-1].strip()
        slug = args.id_prefix + slugify(leaf)
        concept = concepts.setdefault(
            slug,
            {
                "id": slug,
                "name": leaf,
                "description": f"yaml-seeded concept for '{entry['topic']}'",
                "aliases": [],
                "kinds": set(),
                "realizations": {},
                "topics": [],
            },
        )
        if entry["value"] not in concept["realizations"]:
            role = "defines"
            concept["realizations"][entry["value"]] = Realization(
                source="mathlib", node_id=entry["value"], role=role, seed=True  # type: ignore[arg-type]
            )
        concept["kinds"].add(node["kind"])
        if entry["topic"] not in concept["topics"]:
            concept["topics"].append(entry["topic"])

    rows = []
    for slug, concept in sorted(concepts.items()):
        kind = "result" if concept["kinds"] <= RESULT_KINDS and concept["kinds"] else "concept"
        rows.append(
            ConceptNode(
                id=concept["id"],
                name=concept["name"],
                description=concept["description"],
                aliases=concept["aliases"],
                kind=kind,  # type: ignore[arg-type]
                realizations=sorted(concept["realizations"].values(), key=lambda r: r.node_id),
            ).model_dump(mode="json")
        )

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print(json.dumps({"seed_concepts": len(rows), "skipped": skipped}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
