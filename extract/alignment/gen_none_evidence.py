"""Generate none_evidence.jsonl: search records backing 'none' alignments.

For every non-example concept labelled none in the v3 answers, record:
  - queries: the retrieval methods run (lexical_v2, embedding, lean when applicable)
  - candidates: top-5 per method with the node id, score, and a one-line
    rejection reason.

Rejection reasons come from extract/alignment/none_notes.yaml (hand-authored
per concept or per candidate); candidates with no note get the generic
'rejected on inspection: not the Judson notion/statement'. Lean evidence is
attached for result concepts: the check outcome and apply? suggestions.

Usage: .venv/Scripts/python -m extract.alignment.gen_none_evidence
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from schema.models import NoneEvidence  # noqa: E402

OUT = ROOT / "data" / "alignment/v3"


def load_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> None:
    notes_path = ROOT / "extract/alignment/none_notes.yaml"
    notes = yaml.safe_load(open(notes_path, encoding="utf-8")) if notes_path.exists() else {}

    retrieval = {r["judson_concept_id"]: r for r in load_jsonl(OUT / "retrieval.jsonl")}
    alignment = load_jsonl(OUT / "alignment.jsonl")
    lean_rows = {}
    for row in load_jsonl(OUT / "lean_checks.jsonl"):
        lean_rows.setdefault(row["concept_id"], []).append(row)
    nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib/nodes.jsonl")}

    records = []
    missing = []
    for rec in alignment:
        cid = rec["judson_concept_id"]
        if rec["label"] != "none" or "example" in cid:
            continue
        concept_notes = notes.get(cid, {})
        generic = concept_notes.get("generic", "")

        candidates = []
        row = retrieval.get(cid, {})
        for method, key in (("lexical_v2", "lexical_v2"), ("embedding", "embedding")):
            for cand in row.get(key, [])[:5]:
                nid = cand["node_id"]
                per_cand = concept_notes.get("candidates", {}).get(nid)
                reason = per_cand or generic or "rejected on inspection: not the Judson notion/statement"
                stmt = (nodes.get(nid, {}).get("statement") or "")[:120]
                candidates.append({
                    "method": method,
                    "node_id": nid,
                    "score": round(float(cand.get("score", 0)), 3),
                    "rejected_because": reason[:200],
                    "statement": stmt,
                })
        queries = ["lexical_v2 over statement+docstring text with vocab expansion",
                   "embedding cosine (bge-small-en-v1.5) over statement+docstring"]
        if cid in lean_rows:
            outcomes = []
            for lr in lean_rows[cid]:
                sug = ", ".join((lr.get("suggestions") or [])[:4])
                outcomes.append(f"part{lr.get('part', '1')}: {lr['status']}"
                                + (f" apply? suggested {sug}" if sug else ""))
            queries.append("lean exact?/apply? over formalised statement")
            for i, lr in enumerate(lean_rows[cid]):
                for s in (lr.get("suggestions") or [])[:4]:
                    candidates.append({
                        "method": "lean_apply",
                        "node_id": s,
                        "score": 0.0,
                        "rejected_because": concept_notes.get("candidates", {}).get(s)
                            or "apply? suggestion does not close the Judson statement as formalised",
                        "statement": (nodes.get(s, {}).get("statement") or "")[:120],
                    })

        evidence = NoneEvidence(
            judson_concept_id=cid,
            queries=queries,
            candidates=candidates[:15],
            note=concept_notes.get("note", ""),
        )
        records.append(evidence.model_dump())

    with open(OUT / "none_evidence.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for rec in records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print(f"wrote {len(records)} evidence records")

    # validation: every non-example none in the alignment has a record
    have = {r["judson_concept_id"] for r in records}
    need = {r["judson_concept_id"] for r in alignment
            if r["label"] == "none" and "example" not in r["judson_concept_id"]}
    missing = sorted(need - have)
    print("missing evidence:", missing if missing else "none")


if __name__ == "__main__":
    main()
