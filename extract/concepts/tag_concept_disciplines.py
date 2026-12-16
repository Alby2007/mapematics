"""Tag concept nodes with disciplines by realization chapters (Brief 6).

A concept's discipline is the discipline of its realization nodes' chapters.
Concepts whose realizations span disciplines (the cross-chapter merges:
frobenius-map, linear-transformation, roots-of-unity, primitive-root-of-unity)
record all of them in disciplines_all, with the alphabetically-first as primary.

Usage: python -m extract.concepts.tag_concept_disciplines [--data data/concepts_fields]
"""

import argparse
import json
from pathlib import Path

DISC = {}
for ch in ("groups", "cyclic", "permute", "cosets", "isomorph", "normal", "homomorph", "matrix", "struct", "actions", "sylow"):
    DISC[ch] = "group_theory"
for ch in ("rings", "poly", "domains"):
    DISC[ch] = "ring_theory"
DISC["vect"] = "linear_algebra"
for ch in ("fields", "finite", "galois"):
    DISC[ch] = "field_theory"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=Path("data/concepts_fields"))
    parser.add_argument("--file", default="judson_concepts.jsonl",
        help="concepts file within --data to tag in place (concepts.jsonl for the merged build)")
    parser.add_argument("--parsed", type=Path, default=Path("data/judson_fields/parsed_blocks.json"))
    args = parser.parse_args(argv)

    parsed = json.load(open(args.parsed, encoding="utf-8"))
    node_disc = {r["id"]: DISC.get(r.get("chapter")) for r in parsed["records"]}

    path = args.data / args.file
    rows = [json.loads(l) for l in path.open(encoding="utf-8") if l.strip()]
    stats = {}
    mixed = []
    for row in rows:
        discs = {node_disc.get((rz or {}).get("node_id")) for rz in row.get("realizations", [])}
        discs.discard(None)
        # primary discipline = discipline of the DEFINES realization's chapter;
        # the concept belongs to where it is defined, not where it is recalled.
        defines_disc = None
        for rz in row.get("realizations", []):
            if (rz or {}).get("role") == "defines":
                defines_disc = node_disc.get((rz or {}).get("node_id"))
                break
        if len(discs) == 1:
            row["discipline"] = next(iter(discs))
        elif len(discs) > 1:
            row["discipline"] = defines_disc or sorted(discs)[0]
            row["disciplines_all"] = sorted(discs)
            mixed.append(row["id"])
        stats[row.get("discipline", "untagged")] = stats.get(row.get("discipline", "untagged"), 0) + 1
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print("concept disciplines:", stats)
    print("mixed-discipline concepts:", mixed)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
