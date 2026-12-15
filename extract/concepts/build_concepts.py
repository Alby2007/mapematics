"""Assemble the final cross-source concept dataset.

Inputs:
- data/concepts/judson_concepts.jsonl   (Judson realizations)
- data/concepts/mathlib_seed_concepts.jsonl  (yaml-seeded mathlib stubs)
- data/alignment/alignment.jsonl        (mathlib realizations per Judson concept)
- data/mathlib/nodes.jsonl              (for twin expansion)

Output: data/concepts/concepts.jsonl

Rules:
1. Each Judson concept gains the mathlib realizations from its alignment record.
2. Twin expansion: for every mathlib realization, the @[to_additive] twin is
   added with role `twin` when the twin node exists in the filtered graph.
3. Seed folding: a seed concept whose defining realization already appears in
   some concept is folded into it (remaining seed realizations join it, keeping
   seed: true). Unfolded seeds become standalone mathlib-only concepts.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from schema.models import ConceptNode, Realization


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--judson-concepts", type=Path, default=Path("data/concepts/judson_concepts.jsonl"))
    parser.add_argument("--seeds", type=Path, default=Path("data/concepts/mathlib_seed_concepts.jsonl"))
    parser.add_argument("--alignment", type=Path, default=Path("data/alignment/alignment.jsonl"))
    parser.add_argument("--mathlib-nodes", type=Path, default=Path("data/mathlib/nodes.jsonl"))
    parser.add_argument("--out", type=Path, default=Path("data/concepts/concepts.jsonl"))
    args = parser.parse_args()

    judson = load_jsonl(args.judson_concepts)
    seeds = load_jsonl(args.seeds)
    alignment = {a["judson_concept_id"]: a for a in load_jsonl(args.alignment)}
    nodes = {}
    with args.mathlib_nodes.open(encoding="utf-8") as handle:
        for line in handle:
            node = json.loads(line)
            nodes[node["id"]] = node

    concepts: dict[str, dict] = {}

    def add_realization(concept: dict, realization: dict) -> None:
        key = (realization["source"], realization["node_id"])
        existing = {(r["source"], r["node_id"]) for r in concept["realizations"]}
        if key in existing:
            # upgrade seed flag if already present
            for r in concept["realizations"]:
                if (r["source"], r["node_id"]) == key and realization.get("seed"):
                    r["seed"] = True
            return
        concept["realizations"].append(dict(realization))

    # 1. judson concepts + alignment realizations
    for concept in judson:
        merged = dict(concept)
        merged["realizations"] = [dict(r) for r in concept["realizations"]]
        record = alignment.get(concept["id"])
        if record:
            for realization in record["mathlib_realizations"]:
                add_realization(merged, realization)
        concepts[concept["id"]] = merged

    # 2. seed folding
    node_to_concept: dict[str, str] = {}
    for concept_id, concept in concepts.items():
        for realization in concept["realizations"]:
            if realization["source"] == "mathlib":
                node_to_concept.setdefault(realization["node_id"], concept_id)

    folded = 0
    standalone = 0
    for seed in seeds:
        seed_nodes = [r["node_id"] for r in seed["realizations"]]
        target = None
        for node_id in seed_nodes:
            if node_id in node_to_concept:
                target = node_to_concept[node_id]
                break
        if target is not None:
            for realization in seed["realizations"]:
                add_realization(concepts[target], realization)
            folded += 1
            # refresh node_to_concept for folded nodes
            for realization in concepts[target]["realizations"]:
                if realization["source"] == "mathlib":
                    node_to_concept.setdefault(realization["node_id"], target)
        else:
            if seed["id"] in concepts:
                raise ValueError(f"seed id collides with judson concept: {seed['id']}")
            concepts[seed["id"]] = dict(seed)
            standalone += 1
            for realization in seed["realizations"]:
                node_to_concept.setdefault(realization["node_id"], seed["id"])

    # 3. twin expansion
    twins_added = 0
    for concept in concepts.values():
        additions = []
        for realization in concept["realizations"]:
            if realization["source"] != "mathlib":
                continue
            node = nodes.get(realization["node_id"])
            if node is None:
                continue
            for flag in node.get("flags", []):
                twin_id = None
                if flag.startswith("to_additive_target:"):
                    twin_id = flag.split(":", 1)[1]
                elif flag.startswith("additive_twin_of:"):
                    twin_id = flag.split(":", 1)[1]
                if twin_id and twin_id in nodes and nodes[twin_id]["kind"] != "boundary":
                    additions.append({"source": "mathlib", "node_id": twin_id, "role": "twin", "seed": False})
        for addition in additions:
            before = len(concept["realizations"])
            add_realization(concept, addition)
            if len(concept["realizations"]) > before:
                twins_added += 1

    rows = []
    for concept_id in sorted(concepts):
        concept = concepts[concept_id]
        rows.append(
            ConceptNode(
                id=concept["id"],
                name=concept["name"],
                description=concept.get("description", ""),
                aliases=concept.get("aliases", []),
                kind=concept["kind"],
                realizations=[Realization(**r) for r in concept["realizations"]],
            ).model_dump(mode="json")
        )

    with args.out.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    stats = {
        "concepts": len(rows),
        "seeds_folded": folded,
        "seeds_standalone": standalone,
        "twins_added": twins_added,
        "with_mathlib": sum(1 for r in rows if any(x["source"] == "mathlib" for x in r["realizations"])),
        "with_judson": sum(1 for r in rows if any(x["source"] == "judson" for x in r["realizations"])),
    }
    print(json.dumps(stats, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
