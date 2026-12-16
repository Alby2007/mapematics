"""Build the canonical concept layer v2 across both books (Brief 6 A1).

Rule changes from v1:
1. like-with-like enforcement: an exact/reformulated/more_general/more_specific
   match requires both sides to have the same concept-layer kind (result vs
   concept). Cross-kind matches are capped at partial. VIOLATIONS FAIL THE BUILD.
2. no inheritance: problem-sequence membership never produces a match row.
   Instead the builder emits builds_toward links to a separate file.
3. coverage required: every non-none row must carry a coverage structure with
   a non-empty shared list. Rows with empty shared coverage are forced to none
   at authoring time — enforced here.
4. every ernst concept not in the hand tables gets an individual mechanical
   none row (computational exercises/examples), never an inherited one.

Output:
- data/alignment/ernst_judson_v2/matches.jsonl       (one row per ernst concept)
- data/alignment/ernst_judson_v2/builds_toward.jsonl (build-up sequence links)
- data/concepts_canonical_v2/canonical_concepts.jsonl
- data/concepts_canonical_v2/summary.json

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.build_canonical_v2
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extract/alignment"))

from ernst_judson_v2a import MATCHES_V2A  # noqa: E402
from ernst_judson_v2b import MATCHES_V2B  # noqa: E402
from ernst_judson_v2c import MATCHES_V2C  # noqa: E402

ALL_MATCHES = {}
for t in (MATCHES_V2A, MATCHES_V2B, MATCHES_V2C):
    overlap = set(ALL_MATCHES) & set(t)
    assert not overlap, f"match table overlap: {overlap}"
    ALL_MATCHES.update(t)

SAME_KIND_LABELS = {"exact", "reformulated", "more_general", "more_specific"}


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    ernst_concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_ernst/ernst_concepts.jsonl")}
    nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/ernst_parsed/nodes.jsonl")}
    judson_concepts = {}
    for p in ("data/concepts/concepts.jsonl", "data/concepts_rings/concepts.jsonl"):
        for c in load_jsonl(ROOT / p):
            judson_concepts[c["id"]] = c
    spec = yaml.safe_load((ROOT / "extract/concepts/ernst_concepts.yaml").read_text(encoding="utf-8"))

    # ---------- enforcement: like-with-like + coverage ----------
    violations = []
    for cid, (jid, label, conf, coverage, note) in sorted(ALL_MATCHES.items()):
        if cid not in ernst_concepts:
            violations.append(f"{cid}: not an ernst concept")
            continue
        if jid != "none" and jid not in judson_concepts:
            violations.append(f"{cid}: unknown judson id {jid}")
            continue
        if label == "none":
            if coverage is not None:
                violations.append(f"{cid}: none row must not carry coverage")
            continue
        if not coverage or not coverage.get("shared"):
            violations.append(f"{cid}: non-none row without shared coverage claims")
        if jid != "none":
            ek = ernst_concepts[cid]["kind"]
            jk = judson_concepts[jid]["kind"]
            if label in SAME_KIND_LABELS and ek != jk:
                violations.append(
                    f"{cid}: {label} cross-kind match ({ek} -> {jk}) to {jid} — "
                    "cross-kind matches are capped at partial")
            if label == "partial" and ek == jk and coverage:
                pass  # fine
    if violations:
        print("MATCH TABLE VIOLATIONS:")
        for v in violations:
            print(" -", v)
        return 1

    # ---------- match rows ----------
    sequences = spec.get("problem_sequences") or {}
    seq_of = {}
    for sname, seq in sequences.items():
        for p in seq.get("problems") or []:
            seq_of[p] = seq["target"]

    rows = []
    mechanical = 0
    for cid in sorted(ernst_concepts):
        if cid in ALL_MATCHES:
            jid, label, conf, coverage, note = ALL_MATCHES[cid]
            rows.append({
                "ernst_concept_id": cid, "judson_concept_id": jid, "label": label,
                "confidence": float(conf), "coverage": coverage, "note": note,
                "provenance": "agent-v2",
            })
            continue
        # everything else: individual mechanical none — never inheritance
        c = ernst_concepts[cid]
        rid = c["realizations"][0]["node_id"]
        kind = nodes.get(rid, {}).get("kind", "?")
        reason = ("computational exercise — no individual Judson counterpart"
                  if kind == "problem" else "worked example — no Judson counterpart")
        rows.append({
            "ernst_concept_id": cid, "judson_concept_id": "none", "label": "none",
            "confidence": 0.8, "coverage": None, "note": reason,
            "provenance": "mechanical",
        })
        mechanical += 1

    outdir = ROOT / "data/alignment/ernst_judson_v2"
    outdir.mkdir(parents=True, exist_ok=True)
    with open(outdir / "matches.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for r in rows:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")

    # ---------- builds_toward links (separate — never matches) ----------
    bt_rows = []
    concept_of_block = {}
    for x in ernst_concepts.values():
        for r in x["realizations"]:
            concept_of_block[r["node_id"]] = x["id"]
    for sname, seq in sequences.items():
        target_block = seq["target"]
        target_concept = concept_of_block.get(target_block)
        for p in seq.get("problems") or []:
            pconcept = concept_of_block.get(p)
            if pconcept and target_concept:
                bt_rows.append({
                    "problem_concept_id": pconcept,
                    "target_concept_id": target_concept,
                    "sequence": sname,
                    "link": "builds_toward",
                })
    with open(outdir / "builds_toward.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for r in bt_rows:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")

    # ---------- canonical concepts ----------
    judson_align = {}
    for path in ("data/alignment/v3.1/alignment.jsonl", "data/alignment/rings_v1.2/alignment.jsonl"):
        for r in load_jsonl(ROOT / path):
            judson_align[r["judson_concept_id"]] = r
    ernst_align = {r["judson_concept_id"]: r for r in load_jsonl(ROOT / "data/alignment/ernst_v2/alignment.jsonl")}

    matched_to = {}
    for r in rows:
        if r["judson_concept_id"] != "none" and r["label"] != "none":
            matched_to.setdefault(r["judson_concept_id"], []).append(r)

    canonical = []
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

    canon_dir = ROOT / "data/concepts_canonical_v2"
    canon_dir.mkdir(parents=True, exist_ok=True)
    with open(canon_dir / "canonical_concepts.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for c in canonical:
            fh.write(json.dumps(c, ensure_ascii=False, sort_keys=True) + "\n")

    in_both = sum(1 for c in canonical if c["in_both_books"])
    exact_both = sum(1 for c in canonical if c["in_both_books"] and any(
        r.get("match_label") == "exact" for r in c["realizations"] if r["source"] == "ernst"))
    summary = {
        "canonical_concepts": len(canonical),
        "present_in_both_books": in_both,
        "exact_matches_in_both": exact_both,
        "ernst_singletons": singletons,
        "judson_concepts": len(judson_align),
        "ernst_concepts": len(ernst_concepts),
        "mechanical_nones": mechanical,
        "builds_toward_links": len(bt_rows),
        "label_distribution": {},
    }
    for r in rows:
        summary["label_distribution"][r["label"]] = summary["label_distribution"].get(r["label"], 0) + 1
    with open(canon_dir / "summary.json", "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=1, sort_keys=True)
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
