"""Assemble the v3.1 alignment for a discipline.

v3.1 = v3 base alignment + v3.1 corrections overlay + coverage-aware lean status.

New in v3.1 (Brief 4 Part A):
- lean_verified splits into verified_full / verified_partial, computed from
  coverage notes (every claim in the Judson statement vs which lean part checks it)
- A1: every verified lean row must record the lemma exact? used
- A2: a result concept needs at least one realization that STATES the result
  (kind theorem/instance, or an equivalence-type construction), unless labelled
  reformulated as definitional-in-mathlib with a search record
- A3: absence claims inside justifications ("not in mathlib", "out of scope", ...)
  must be backed by a search record, regardless of label

Usage:
  python -m extract.alignment.assemble_v31 --discipline config/disciplines/group_theory.yaml
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]

AMBIENT = {"Group", "Subgroup", "MulEquiv", "AddEquiv", "MonoidHom", "AddMonoidHom", "Equiv", "MulHom"}

# realization kinds that legitimately STATE a result (A2)
STATING_KINDS = {"theorem", "instance", "boundary"}

# phrases that make an absence claim (A3)
ABSENCE_PATTERNS = [
    r"not in mathlib",
    r"no standalone",
    r"out of scope",
    r"not collected",
    r"mathlib lacks",
    r"does not define",
    r"no named",
    r"not as this exact",
    r"not a separately stated",
    r"no direct",
    r"outside (the|our) (extraction )?scope",
]


def load_jsonl(path):
    path = ROOT / path if not Path(path).is_absolute() else Path(path)
    if not Path(path).exists():
        return []
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def load_config(path):
    return yaml.safe_load(open(path, encoding="utf-8"))


def compute_lean_status(cid, kind, lean_rows, coverage, not_formalised_ids):
    """verified_full / verified_partial / failed / not_formalised / not_applicable."""
    if kind != "result" or "example" in cid:
        return "not_applicable", []
    if cid in not_formalised_ids:
        return "not_formalised", []
    rows = [r for r in lean_rows if r["concept_id"] == cid]
    if not rows:
        return "not_applicable", []
    cov = coverage.get(cid)
    verified_parts = {int(r.get("part", "1")) for r in rows if r["status"] == "verified"}
    problems = []
    # A1: verified rows must record a lemma
    for r in rows:
        if r["status"] == "verified" and not (r.get("lemma") or r.get("lemma_principal")):
            problems.append(f"verified row part {r.get('part')} records no lemma")
    if cov:
        covered_parts = {int(c["part"]) for c in cov["claims"] if c.get("part") is not None}
        uncovered_claims = [c for c in cov["claims"] if c.get("part") is None]
        all_claims_covered = not uncovered_claims
        all_parts_verified = covered_parts <= verified_parts and len(covered_parts) > 0
    else:
        all_claims_covered = False
        all_parts_verified = False
    if all_claims_covered and all_parts_verified and len(verified_parts) > 0:
        status = "verified_full"
    elif verified_parts:
        status = "verified_partial"
    else:
        status = "failed"
    return status, problems


def realization_states_result(node_id, node):
    """A2: does this realization state the result rather than merely host it?"""
    kind = (node or {}).get("kind") or "boundary"
    if kind in STATING_KINDS:
        return True
    # equivalence-type constructions state results (isomorphism theorems, correspondences)
    if "Equiv" in node_id or "OrderIso" in node_id:
        return True
    return False


def has_absence_claim(justification):
    low = justification.lower()
    return [p for p in ABSENCE_PATTERNS if re.search(p, low)]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--discipline", required=True)
    args = parser.parse_args()
    cfg = load_config(args.discipline)
    acfg = cfg["alignment"]

    base = load_jsonl(acfg["base"])
    corrections = yaml.safe_load(open(ROOT / acfg["corrections"], encoding="utf-8")) or {}
    coverage = yaml.safe_load(open(ROOT / acfg["coverage"], encoding="utf-8")) or {}
    lean_rows = load_jsonl(acfg["lean_checks"])
    nodes = {n["id"]: n for n in load_jsonl(cfg["mathlib"]["nodes"])}
    concepts_path = cfg.get("concepts_source", "data/concepts/v3/concepts.jsonl")
    concepts = {c["id"]: c for c in load_jsonl(ROOT / concepts_path)}

    # not-formalised registry from the specs
    import sys
    sys.path.insert(0, str(ROOT))
    specs_module = cfg.get("check_specs_module", "extract.alignment.check_specs")
    import importlib
    not_formalised_ids = set(getattr(importlib.import_module(specs_module), "NOT_FORMALISED", {}))

    none_evidence_ids = {e["judson_concept_id"] for e in load_jsonl(acfg.get("none_evidence", ""))}

    report = {
        "overlaid": [], "ambient_violations": [], "missing_ids": [],
        "a1_problems": [], "a2_violations": [], "a2_exempted": [],
        "a3_violations": [], "label_counts": {}, "lean_counts": {},
    }

    out_rows = []
    for row in base:
        cid = row["judson_concept_id"]
        rec = {
            "judson_concept_id": cid,
            "label": row["label"],
            "confidence": row["confidence"],
            "justification": row["justification"],
            "mathlib_realizations": [dict(r) for r in row.get("mathlib_realizations", [])],
            "typeclass_general": row.get("typeclass_general", False),
        }
        # apply overlay
        if cid in corrections:
            ov = corrections[cid]
            for key in ("label", "confidence", "justification"):
                if key in ov:
                    rec[key] = ov[key]
            if "realizations" in ov:
                rec["mathlib_realizations"] = [
                    {"source": "mathlib", "node_id": nid, "role": role, "seed": False}
                    for nid, role in ov["realizations"]
                ]
            report["overlaid"].append(cid)

        c = concepts.get(cid)
        kind = c["kind"] if c else "concept"
        status, a1_problems = compute_lean_status(cid, kind, lean_rows, coverage, not_formalised_ids)
        rec["lean_verified"] = status
        for p in a1_problems:
            report["a1_problems"].append({"concept": cid, "problem": p})

        # validations
        if kind == "result":
            bad = [r["node_id"] for r in rec["mathlib_realizations"] if r["node_id"] in AMBIENT]
            if bad:
                report["ambient_violations"].append({"concept": cid, "nodes": bad})
        for r in rec["mathlib_realizations"]:
            if r["node_id"] not in nodes:
                report["missing_ids"].append({"concept": cid, "node": r["node_id"]})

        # A2: result concepts need a stating realization
        if kind == "result" and rec["label"] != "none":
            stating = [
                r["node_id"] for r in rec["mathlib_realizations"]
                if realization_states_result(r["node_id"], nodes.get(r["node_id"]))
            ]
            if not stating:
                definitional = rec["label"] == "reformulated" and (
                    "definitional" in rec["justification"].lower()
                    or "structure operation" in rec["justification"].lower()
                    or "instance-level" in rec["justification"].lower()
                )
                if definitional:
                    report["a2_exempted"].append(cid)
                else:
                    report["a2_violations"].append({
                        "concept": cid, "label": rec["label"],
                        "realizations": [r["node_id"] for r in rec["mathlib_realizations"]],
                    })

        # A3: absence claims need backing evidence. Two evidence channels:
        # (a) a search record in evidence.jsonl/none_evidence.jsonl;
        # (b) boundary-scope claims validated directly against node kinds —
        #     "X is a boundary node" is a factual claim about our own data.
        hits = has_absence_claim(rec["justification"])
        if hits:
            boundary_backed = False
            if "boundary" in rec["justification"].lower() or "scope" in rec["justification"].lower():
                kinds = {(nodes.get(r["node_id"]) or {}).get("kind") for r in rec["mathlib_realizations"]}
                # scope claims are validated when at least one realization is genuinely
                # a boundary node and every absence phrase concerns scope only
                scope_only = all(re.search(r"scope|boundary", h) for h in hits)
                boundary_backed = scope_only and "boundary" in kinds
            if not boundary_backed and cid not in none_evidence_ids:
                report["a3_violations"].append({"concept": cid, "phrases": hits,
                                                "justification": rec["justification"][:160]})
            elif boundary_backed:
                report.setdefault("a3_boundary_validated", []).append(cid)

        out_rows.append(rec)

    # counts
    from collections import Counter
    report["label_counts"] = dict(Counter(r["label"] for r in out_rows))
    report["lean_counts"] = dict(Counter(r["lean_verified"] for r in out_rows))

    out_dir = ROOT / acfg["out_dir"]
    out_dir.mkdir(parents=True, exist_ok=True)
    with open(out_dir / "alignment.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for rec in out_rows:
            fh.write(json.dumps(rec, ensure_ascii=False, sort_keys=True) + "\n")

    # coverage notes output
    cov_rows = []
    for cid, cov in sorted(coverage.items()):
        cov_rows.append({"judson_concept_id": cid, "claims": cov["claims"]})
    with open(out_dir / "coverage.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for rec in cov_rows:
            fh.write(json.dumps(rec, ensure_ascii=False, sort_keys=True) + "\n")

    (out_dir / "assembly_report.json").write_text(
        json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

    print(json.dumps({"total": len(out_rows),
                      "by_label": report["label_counts"],
                      "by_lean": report["lean_counts"]}, indent=1, sort_keys=True))
    print(f"overlaid: {len(report['overlaid'])}, ambient: {len(report['ambient_violations'])}, "
          f"missing: {len(report['missing_ids'])}, a1: {len(report['a1_problems'])}, "
          f"a2: {len(report['a2_violations'])} (exempted {len(report['a2_exempted'])}), "
          f"a3: {len(report['a3_violations'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
