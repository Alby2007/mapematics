"""Generate review/alignment_sample_ernst_judson_v2.md (Brief 6).

30 book-to-book matches drawn by seeded random from the v2 alignment,
stratified across labels, EXCLUDING the 30 pairs of the first sample.
Hash-pinned to the v2 matches file; verdicts blank.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.gen_sample_ernst_judson_v2
"""

from __future__ import annotations

import hashlib
import json
import random
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = 20260702


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


def main() -> int:
    import sys as _sys
    matches = load_jsonl("data/alignment/ernst_judson_v2/matches.jsonl")
    matches_bytes = (ROOT / "data/alignment/ernst_judson_v2/matches.jsonl").read_bytes()
    sha = hashlib.sha256(matches_bytes).hexdigest()

    # first-sample exclusions (ernst concept ids)
    first = (ROOT / "review/alignment_sample_ernst_judson.md").read_text(encoding="utf-8")
    excluded = set(re.findall(r"^## \d+\. `([a-z0-9_-]+)`", first, re.M))
    assert len(excluded) == 30, len(excluded)

    es = json.loads((ROOT / "cache/ernst_statements.json").read_text(encoding="utf-8"))
    # judson statements: from the concept files
    judson_concepts = {}
    for p in ("data/concepts/concepts.jsonl", "data/concepts/judson_concepts.jsonl", "data/concepts_rings/judson_concepts.jsonl", "data/concepts_rings/concepts.jsonl"):
        if (ROOT / p).exists():
            for c in load_jsonl(p):
                judson_concepts[c["id"]] = c
    judson_nodes = {}
    for p in ("data/judson/nodes.jsonl", "data/judson_rings/nodes.jsonl"):
        if (ROOT / p).exists():
            for n in load_jsonl(p):
                judson_nodes[n["id"]] = n
    ernst_concepts = {c["id"]: c for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}

    # candidate pool: non-none matches not in the first sample
    pool = [m for m in matches
            if m["label"] != "none" and m["judson_concept_id"] != "none"
            and m["ernst_concept_id"] not in excluded]
    # also sample some none rows for calibration (blank-pair checking)
    none_pool = [m for m in matches
                 if m["label"] == "none" and m["ernst_concept_id"] not in excluded
                 and ernst_concepts.get(m["ernst_concept_id"], {}).get("kind") == "result"]

    rng = random.Random(SEED)
    # stratified: take as many per label as proportional, target 27 aligned + 3 none
    by_label = {}
    for m in pool:
        by_label.setdefault(m["label"], []).append(m)
    chosen = []
    quotas = {"exact": 14, "partial": 6, "more_general": 3, "more_specific": 2, "reformulated": 2}
    for label, q in quotas.items():
        rows = sorted(by_label.get(label, []), key=lambda r: r["ernst_concept_id"])
        rng.shuffle(rows)
        chosen.extend(rows[:q])
    none_rows = sorted(none_pool, key=lambda r: r["ernst_concept_id"])
    rng.shuffle(none_rows)
    chosen.extend(none_rows[:3])
    chosen = chosen[:30]
    rng.shuffle(chosen)

    def ernst_stmt(cid):
        triple = es.get(cid)
        if triple:
            return (triple[1] or cid), (triple[2] or "")
        return cid, ""

    def judson_stmt(jcid):
        c = judson_concepts.get(jcid, {})
        stmt = ""
        for r in c.get("realizations", []):
            if r.get("source") == "judson" and r.get("role") == "defines":
                stmt = judson_nodes.get(r["node_id"], {}).get("statement") or ""
                break
        if not stmt:
            stmt = judson_nodes.get(jcid, {}).get("statement") or ""
        return (c.get("name") or jcid), stmt

    lines = [
        "# Alignment review sample — Ernst to Judson, book-to-book v2 (Brief 6)",
        "",
        f"alignment-sha256: {sha}",
        f"seed: {SEED}",
        "",
        "30 book-to-book matches drawn by seeded random from the v2 alignment, stratified",
        "across labels, EXCLUDING all 30 pairs reviewed in the first sample.",
        "Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.",
        "",
    ]
    for i, m in enumerate(chosen, 1):
        cid, jcid = m["ernst_concept_id"], m["judson_concept_id"]
        ename, estmt = ernst_stmt(cid)
        lines.append(f"## {i}. `{cid}` ↔ `{jcid}` — proposed: **{m['label']}** (confidence {m['confidence']})")
        lines.append("")
        lines.append(f"Ernst ({ename}):")
        lines.append("")
        lines.append("> " + (estmt or "(no statement extracted)"))
        lines.append("")
        if jcid != "none":
            jname, jstmt = judson_stmt(jcid)
            lines.append(f"Judson ({jname}):")
            lines.append("")
            lines.append("> " + (jstmt or "(no statement extracted)"))
            lines.append("")
        note = m.get("note") or m.get("justification") or ""
        if note:
            lines.append(f"Note: {note}")
            lines.append("")
        lines.append("verdict:")
        lines.append("")
        lines.append("")

    out = Path(_sys.argv[1]) if len(_sys.argv) > 1 else ROOT / "review/alignment_sample_ernst_judson_v2.md"
    out.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"wrote {out} with {len(chosen)} items, sha {sha[:12]}")
    labels = {}
    for m in chosen:
        labels[m["label"]] = labels.get(m["label"], 0) + 1
    print("label mix:", labels)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
