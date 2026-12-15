"""Assemble the v3 alignment.

Inputs:
  extract/alignment/answers.yaml                 — v2 base answers (never modified)
  extract/alignment/answers_v3_corrections.yaml  — full-replacement overlay entries
  data/alignment/v3/lean_checks.jsonl            — exact?/apply? results per concept
  extract/alignment/check_specs.py               — NOT_FORMALISED registry

Output:
  data/alignment/v3/alignment.jsonl  — schema-validated AlignmentRecords
  data/alignment/v3/assembly_report.json

Rules enforced here (validation, not prompt):
  - result concepts never use ambient structures as realizations
    (Group, Subgroup, MulEquiv, MonoidHom, MulAut, MulAction, etc — the bare
    structures, not lemmas about them)
  - lean_verified is one of verified/failed/not_formalised/not_applicable
  - a lean-verified lemma is prepended to the realizations when missing
  - typeclass_general defaults false
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from schema.models import AlignmentRecord  # noqa: E402

OUT = ROOT / "data" / "alignment" / "v3"

AMBIENT = {
    "Group", "Subgroup", "MulEquiv", "MonoidHom", "MulAut", "MulAction",
    "CommGroup", "Monoid", "Semigroup", "One", "Mul", "Inv", "AddGroup",
    "Equiv", "Equiv.Perm", "SubgroupClass", "AddSubgroup",
}


def load_jsonl(path: Path) -> list[dict]:
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> None:
    base = yaml.safe_load(open(ROOT / "extract/alignment/answers.yaml", encoding="utf-8"))
    overlay_path = ROOT / "extract/alignment/answers_v3_corrections.yaml"
    overlay = yaml.safe_load(open(overlay_path, encoding="utf-8")) if overlay_path.exists() else {}
    from extract.alignment.check_specs import NOT_FORMALISED

    concepts = load_jsonl(ROOT / "data/concepts/judson_concepts.jsonl")
    kinds = {c["id"]: c["kind"] for c in concepts}
    names = {c["id"]: c.get("name", "") for c in concepts}

    from extract.alignment.check_specs import WITNESSES

    lean_rows = {}
    lean_path = OUT / "lean_checks.jsonl"
    if lean_path.exists():
        for row in load_jsonl(lean_path):
            key = (row["concept_id"], int(row.get("part", "1")))
            # prefer verified over failed for multi-part
            prev = lean_rows.get(row["concept_id"], {"verified": [], "failed": [], "suggestions": []})
            if row["status"] == "verified" and row.get("lemma"):
                lemma = row.get("lemma_principal") or row["lemma"]
                prev["verified"].append({"part": key[1], "lemma": lemma})
            elif row["status"] == "verified" and row.get("verification") == "witness":
                decl = WITNESSES.get((row["concept_id"], key[1]), (None, None))[1]
                if decl:
                    prev["verified"].append({"part": key[1], "lemma": decl, "witness": True})
                else:
                    prev["verified"].append({"part": key[1], "lemma": None, "witness": True})
            elif row["status"] in ("failed", "timeout"):
                prev["failed"].append({"part": key[1], "suggestions": row.get("suggestions") or []})
            for s in row.get("suggestions") or []:
                if s not in prev["suggestions"]:
                    prev["suggestions"].append(s)
            lean_rows[row["concept_id"]] = prev

    nodes = {n["id"] for n in load_jsonl(ROOT / "data/mathlib/nodes.jsonl")}
    records = []
    report = {"overlaid": sorted(overlay), "lean_injected": [], "ambient_violations": [],
              "missing_ids": [], "counts": {}}

    for cid in sorted(base):
        ans = dict(overlay.get(cid) or base[cid])
        kind = kinds.get(cid, "concept")
        is_example = "example" in cid

        # lean_verified status
        if kind != "result":
            lv = "not_applicable"
        elif cid in NOT_FORMALISED:
            lv = "not_formalised"
        elif cid in lean_rows and lean_rows[cid]["verified"]:
            lv = "verified"
        else:
            lv = "failed"  # every result is either formalised or registered not_formalised

        # inject verified lemmas as realizations if absent — but a verified
        # lemma on a none-labelled concept is a conflict: report it instead of
        # silently flipping the label; the overlay must resolve it by hand.
        reals = [list(r) for r in ans.get("realizations", [])]
        if cid in lean_rows and lean_rows[cid]["verified"]:
            if ans["label"] == "none":
                report.setdefault("label_conflicts", []).append(
                    {"concept": cid, "issue": "lean-verified but labelled none",
                     "lemmas": [v["lemma"] for v in lean_rows[cid]["verified"]]})
            else:
                # trivial proof artifacts are not realizations of the concept
                artifact = {"Nonempty.intro", "instNonemptyOfInhabited", "id", "Eq.symm", "Iff.symm"}
                for v in lean_rows[cid]["verified"]:
                    lemma = v["lemma"]
                    if lemma in artifact:
                        continue
                    if lemma in nodes and not any(r[0] == lemma for r in reals):
                        reals.insert(0, [lemma, "characterizes"])
                        report["lean_injected"].append({"concept": cid, "lemma": lemma})

        # validations
        if kind == "result":
            bad = [r[0] for r in reals if r[0] in AMBIENT]
            if bad:
                report["ambient_violations"].append({"concept": cid, "nodes": bad})
        for r in reals:
            if r[0] not in nodes:
                report["missing_ids"].append({"concept": cid, "node": r[0]})

        rec = AlignmentRecord(
            judson_concept_id=cid,
            label=ans["label"],
            confidence=float(ans["confidence"]),
            justification=ans["justification"][:400],
            mathlib_realizations=[
                {"source": "mathlib", "node_id": r[0], "role": r[1]} for r in reals
            ],
            typeclass_general=bool(ans.get("typeclass_general", False)),
            lean_verified=lv,
        )
        records.append(rec.model_dump())

    OUT.mkdir(parents=True, exist_ok=True)
    with open(OUT / "alignment.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for rec in records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

    from collections import Counter
    report["counts"] = {
        "total": len(records),
        "by_label": dict(Counter(r["label"] for r in records)),
        "by_lean": dict(Counter(r["lean_verified"] for r in records)),
        "typeclass_general": sum(1 for r in records if r["typeclass_general"]),
    }
    json.dump(report, open(OUT / "assembly_report.json", "w", encoding="utf-8"), indent=2)
    print(json.dumps(report["counts"], indent=2))
    print(f"overlaid: {len(report['overlaid'])}, lean-injected: {len(report['lean_injected'])}, "
          f"ambient violations: {len(report['ambient_violations'])}, missing ids: {len(report['missing_ids'])}")


if __name__ == "__main__":
    main()
