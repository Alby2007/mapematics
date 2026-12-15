"""Mark cross_discipline on the combined Judson edges (Brief 4).

An edge is cross-discipline when its endpoints belong to different chapter
groups: the 11 group-theory chapters vs the 3 ring-theory chapters. In Judson
the direction is always ring -> group (group theory comes first in the book);
a test enforces it.

Usage: python -m extract.judson.mark_cross_discipline
"""

import json
from pathlib import Path

GROUP_CHAPTERS = {"groups", "cyclic", "permute", "cosets", "isomorph", "normal",
                  "homomorph", "matrix", "struct", "actions", "sylow"}
RING_CHAPTERS = {"rings", "poly", "domains"}


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    data = Path("data/judson_rings")
    parsed = json.load(open(data / "parsed_blocks.json", encoding="utf-8"))
    discipline = {}
    for r in parsed["records"]:
        if r["chapter"] in GROUP_CHAPTERS:
            discipline[r["id"]] = "group_theory"
        elif r["chapter"] in RING_CHAPTERS:
            discipline[r["id"]] = "ring_theory"

    edges = load_jsonl(data / "edges.jsonl")
    marked = []
    stats = {"cross": 0, "within": 0, "wrong_direction": 0}
    for e in edges:
        ds, dd = discipline.get(e["src"]), discipline.get(e["dst"])
        cross = bool(ds and dd and ds != dd)
        if cross:
            stats["cross"] += 1
            if not (ds == "ring_theory" and dd == "group_theory"):
                stats["wrong_direction"] += 1
        else:
            stats["within"] += 1
        row = dict(e)
        row["cross_discipline"] = cross
        marked.append(row)

    with open(data / "edges.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for row in marked:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print(stats)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
