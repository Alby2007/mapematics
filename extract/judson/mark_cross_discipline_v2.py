"""Mark cross_discipline on the 18-chapter Judson edges (Brief 6).

Generalizes mark_cross_discipline.py (frozen, group/ring only) to four
disciplines. Direction is no longer constrained to ring -> group: field
theory and linear algebra sit after both in the book, so cross edges can
run field -> group, field -> ring, field -> linear_algebra, etc. The pair
of disciplines is recorded on each cross edge as the brief requires.

Usage: python -m extract.judson.mark_cross_discipline_v2
"""

import json
from pathlib import Path

DISCIPLINE_BY_CHAPTER = {}
for ch in ("groups", "cyclic", "permute", "cosets", "isomorph", "normal",
           "homomorph", "matrix", "struct", "actions", "sylow"):
    DISCIPLINE_BY_CHAPTER[ch] = "group_theory"
for ch in ("rings", "poly", "domains"):
    DISCIPLINE_BY_CHAPTER[ch] = "ring_theory"
DISCIPLINE_BY_CHAPTER["vect"] = "linear_algebra"
for ch in ("fields", "finite", "galois"):
    DISCIPLINE_BY_CHAPTER[ch] = "field_theory"


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    data = Path("data/judson_fields")
    parsed = json.load(open(data / "parsed_blocks.json", encoding="utf-8"))
    discipline = {}
    for r in parsed["records"]:
        d = DISCIPLINE_BY_CHAPTER.get(r.get("chapter"))
        if d:
            discipline[r["id"]] = d

    edges = load_jsonl(data / "edges.jsonl")
    marked = []
    stats = {"cross": 0, "within": 0, "pairs": {}}
    for e in edges:
        ds, dd = discipline.get(e["src"]), discipline.get(e["dst"])
        cross = bool(ds and dd and ds != dd)
        row = dict(e)
        row["cross_discipline"] = cross
        if cross:
            pair = "-".join(sorted([ds, dd]))
            row["discipline_pair"] = sorted([ds, dd])
            stats["cross"] += 1
            stats["pairs"][pair] = stats["pairs"].get(pair, 0) + 1
        else:
            stats["within"] += 1
        marked.append(row)

    with open(data / "edges.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for row in marked:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")

    print("cross-discipline edges:", stats["cross"], "within:", stats["within"])
    print("pairs:", json.dumps(stats["pairs"], sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
