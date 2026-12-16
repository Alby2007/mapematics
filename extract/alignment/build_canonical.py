"""Build the canonical concept layer across both books (Brief 5 Part D).

Each canonical concept can have realizations in judson, ernst and mathlib at
once. Matching rules, in priority order:
1. the hand-authored MATCHES tables (agent judgement, brief item (c))
2. problem-sequence inheritance: a problem in a build-up sequence inherits its
   target theorem's match at reduced confidence
3. mechanical none for everything else (computational exercises, examples)

Output:
- data/alignment/ernst_judson.jsonl   (one row per ernst concept)
- data/concepts_canonical/canonical_concepts.jsonl
- data/concepts_canonical/summary.json

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.build_canonical
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extract/alignment"))

from ernst_judson_matches import MATCHES  # noqa: E402
from ernst_judson_matches2 import MATCHES2, MATCHES3  # noqa: E402

ALL_MATCHES = {}
for t in (MATCHES, MATCHES2, MATCHES3):
    overlap = set(ALL_MATCHES) & set(t)
    assert not overlap, f"match table overlap: {overlap}"
    ALL_MATCHES.update(t)


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    ernst_concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_ernst/ernst_concepts.jsonl")}
    nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/ernst_parsed/nodes.jsonl")}
    spec = yaml.safe_load((ROOT / "extract/concepts/ernst_concepts.yaml").read_text(encoding="utf-8"))
    sequences = spec.get("problem_sequences") or {}
    seq_of = {}
    for seq in sequences.values():
        for p in seq.get("problems") or []:
            seq_of[p] = seq["target"]

    rows = []
    inherited = 0
    mechanical = 0
    for cid in sorted(ernst_concepts):
        if cid in ALL_MATCHES:
            jcid, label, conf, note = ALL_MATCHES[cid]
            rows.append({
                "ernst_concept_id": cid, "judson_concept_id": jcid, "label": label,
                "confidence": str(conf), "note": note, "provenance": "agent",
            })
            continue
        # problem-sequence inheritance: map block id -> concept id first
        c = ernst_concepts[cid]
        rid = c["realizations"][0]["node_id"]
        target_block = seq_of.get(rid)
        if target_block:
            # find the concept whose realization is the target block
            target_concept = next((x["id"] for x in ernst_concepts.values()
                                   if any(r["node_id"] == target_block for r in x["realizations"])), None)
            if target_concept and target_concept in ALL_MATCHES:
                jcid, label, conf, note = ALL_MATCHES[target_concept]
                rows.append({
                    "ernst_concept_id": cid, "judson_concept_id": jcid, "label": label,
                    "confidence": str(round(float(conf) - 0.15, 2)),
                    "note": f"inherited via build-up sequence to {target_concept}: {note}",
                    "provenance": "sequence-inheritance",
                })
                inherited += 1
                continue
        kind = nodes.get(rid, {}).get("kind", "?")
        reason = ("computational exercise — no individual Judson counterpart"
                  if kind == "problem" else "worked example — no Judson counterpart")
        rows.append({
            "ernst_concept_id": cid, "judson_concept_id": "none", "label": "none",
            "confidence": "0.8", "note": reason, "provenance": "mechanical",
        })
        mechanical += 1

    out = ROOT / "data/alignment/ernst_judson.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for r in rows:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")

    # ---- canonical concepts ----
    # a canonical concept per judson concept, absorbing the ernst concepts matched to it;
    # ernst concepts with no match become singleton canonicals.
    judson_align = {}
    for path in ("data/alignment/v3.1/alignment.jsonl", "data/alignment/rings_v1.2/alignment.jsonl"):
        for r in load_jsonl(ROOT / path):
            judson_align[r["judson_concept_id"]] = r
    ernst_align = {r["judson_concept_id"]: r for r in load_jsonl(ROOT / "data/alignment/ernst/alignment.jsonl")}

    matched_to = {}
    for r in rows:
        if r["judson_concept_id"] != "none" and r["label"] != "none":
            matched_to.setdefault(r["judson_concept_id"], []).append(r)

    canonical = []
    covered_judson = set()
    for jcid in sorted(judson_align):
        ernst_rows = matched_to.get(jcid, [])
        realizations = [{"source": "judson", "concept_id": jcid}]
        for er in ernst_rows:
            realizations.append({"source": "ernst", "concept_id": er["ernst_concept_id"], "match_label": er["label"]})
        jmath = [x["node_id"] for x in judson_align[jcid]["mathlib_realizations"]]
        if jmath:
            realizations.append({"source": "mathlib", "node_ids": jmath})
        canonical.append({
            "canonical_id": f"canon-{jcid}",
            "primary": jcid,
            "realizations": realizations,
            "in_both_books": bool(ernst_rows),
        })
        covered_judson.add(jcid)

    singletons = 0
    for r in rows:
        if r["judson_concept_id"] == "none":
            realizations = [{"source": "ernst", "concept_id": r["ernst_concept_id"]}]
            emath = [x["node_id"] for x in ernst_align[r["ernst_concept_id"]]["mathlib_realizations"]]
            if emath:
                realizations.append({"source": "mathlib", "node_ids": emath})
            canonical.append({
                "canonical_id": f"canon-ernst-{r['ernst_concept_id']}",
                "primary": r["ernst_concept_id"],
                "realizations": realizations,
                "in_both_books": False,
            })
            singletons += 1

    canon_dir = ROOT / "data/concepts_canonical"
    canon_dir.mkdir(parents=True, exist_ok=True)
    with open(canon_dir / "canonical_concepts.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for c in canonical:
            fh.write(json.dumps(c, ensure_ascii=False, sort_keys=True) + "\n")

    both = sum(1 for c in canonical if c["in_both_books"])
    exact_both = sum(1 for c in canonical if c["in_both_books"] and any(
        r.get("match_label") == "exact" for r in c["realizations"] if r["source"] == "ernst"))
    summary = {
        "canonical_concepts": len(canonical),
        "judson_anchored": len(covered_judson),
        "ernst_singletons": singletons,
        "present_in_both_books": both,
        "exact_matches_in_both": exact_both,
        "sequence_inherited_rows": inherited,
        "mechanical_none_rows": mechanical,
    }
    (canon_dir / "summary.json").write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
    print(json.dumps(summary, sort_keys=True))
    print(f"wrote {len(rows)} ernst->judson rows")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
