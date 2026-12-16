"""Cross-discipline vs within-discipline breakdown of ring-theory scoring (Brief 4 Part D).

A concept edge is cross-discipline when its source is a ring-chapter concept and
its target is a group-chapter concept. Discipline assignment uses the defining
judson realization of each concept.

Usage: python -m extract.scoring.cross_breakdown
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

RING_CHAPTERS = ("rings", "poly", "domains")


def chapter_of_node(nid: str) -> str:
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def main() -> int:
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_rings/concepts.jsonl", encoding="utf-8") if l.strip()]
    discipline = {}
    for c in concepts:
        chapters = set()
        for r in c.get("realizations", []):
            if r["source"] == "judson" and r["role"] == "defines":
                chapters.add(chapter_of_node(r["node_id"]))
        if any(ch in RING_CHAPTERS for ch in chapters):
            discipline[c["id"]] = "ring"
        elif chapters:
            discipline[c["id"]] = "group"
        else:
            discipline[c["id"]] = "mathlib-only"

    results = {}
    for subset in ("all", "conf85", "leanfull"):
        path = ROOT / f"data/scores/rings_v1/{subset}/metric1_edges.json"
        if not path.exists():
            continue
        edges = [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]
        buckets = {"cross_discipline": [], "within_discipline": [], "other": []}
        for e in edges:
            src_d = discipline.get(e["src"], "?")
            dst_d = discipline.get(e["dst"], "?")
            confirmed = bool((e.get("hops") or {}).get("merged"))
            if src_d == "ring" and dst_d == "group":
                buckets["cross_discipline"].append((e, confirmed))
            elif src_d == "ring" and dst_d == "ring":
                buckets["within_discipline"].append((e, confirmed))
            else:
                buckets["other"].append((e, confirmed))
        out = {}
        for name, rows in buckets.items():
            total = len(rows)
            conf = sum(1 for _, c in rows if c)
            out[name] = {"total": total, "confirmed": conf, "rate": round(conf / total, 4) if total else None}
        results[subset] = out

    out_path = ROOT / "data/scores/rings_v1/cross_breakdown.json"
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(results, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(json.dumps(results, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
