"""Assemble Ernst layer-2 answer files into the edge layer (Brief 5 Part C).

Reads the per-chapter answer YAMLs + the parser's xref edges, validates all
references, marks cross-discipline edges (ring-chapter source citing a
group-chapter target), and writes data/ernst_parsed/edges.jsonl in the same
schema as the judson edge layers.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.ernst.assemble_edges
"""

from __future__ import annotations

import json
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]

ANSWER_FILES = [
    "answers_intro_groups.yaml",
    "answers_subgroups.yaml",
    "answers_families.yaml",
    "answers_cosets.yaml",
    "answers_products.yaml",
    "answers_homomorphisms.yaml",
    "answers_intro_rings.yaml",
]


def main() -> int:
    parsed = ROOT / "data/ernst_parsed"
    nodes = [json.loads(l) for l in open(parsed / "nodes.jsonl", encoding="utf-8") if l.strip()]
    node_ids = {n["id"] for n in nodes}
    discipline = {n["id"]: n.get("discipline") for n in nodes}

    edges = []
    stats = {"statement_uses": 0, "proof_uses": 0, "xref": 0, "cross_discipline": 0}
    for fname in ANSWER_FILES:
        answers = yaml.safe_load((ROOT / "extract/ernst" / fname).read_text(encoding="utf-8"))
        for cid, ans in sorted(answers.items()):
            for relation, key in [("statement_uses", "s"), ("proof_uses", "p")]:
                for entry in (ans or {}).get(key) or []:
                    tgt, conf, why = entry
                    assert tgt in node_ids, f"{fname}:{cid} references unknown {tgt}"
                    cross = bool(discipline.get(cid) == "ring" and discipline.get(tgt) == "group")
                    edges.append({
                        "src": cid,
                        "dst": tgt,
                        "relation": relation,
                        "provenance": "agent",
                        "confidence": conf,
                        "evidence": why,
                        "cross_discipline": cross,
                    })
                    stats[relation] += 1
                    stats["cross_discipline"] += int(cross)

    # merge xref edges (already discipline-marked by the parser)
    for line in open(parsed / "edges.xref.jsonl", encoding="utf-8"):
        if line.strip():
            e = json.loads(line)
            e["relation"] = "statement_uses"
            edges.append(e)
            stats["xref"] += 1
            stats["cross_discipline"] += int(bool(e.get("cross_discipline")))

    # dedupe (xref may duplicate an authored edge)
    seen = set()
    unique = []
    for e in sorted(edges, key=lambda x: (x["src"], x["dst"], x["relation"], x["provenance"])):
        key = (e["src"], e["dst"], e["relation"])
        if key in seen:
            continue
        seen.add(key)
        unique.append(e)

    out = parsed / "edges.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for e in unique:
            fh.write(json.dumps(e, ensure_ascii=False, sort_keys=True) + "\n")

    cross = [e for e in unique if e.get("cross_discipline")]
    print(f"wrote {len(unique)} edges to {out.relative_to(ROOT)}")
    print(f"  statement_uses: {stats['statement_uses']}, proof_uses: {stats['proof_uses']}, xref: {stats['xref']}")
    print(f"  cross-discipline (ring -> group): {len(cross)}")
    for e in cross:
        print(f"    {e['src']} -> {e['dst']} ({e['relation']}, {e['provenance']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
