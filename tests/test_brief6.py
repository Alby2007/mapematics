"""Brief 6 test suite: like-with-like book-to-book enforcement, builds_toward
separation, placeholder-text rejection, hypothesis audit and status vocabulary,
rate-null pairing, detector inclusion fixtures.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


# ---------- 1. like-with-like: no exact cross-kind book-to-book matches ----

def test_no_exact_cross_kind_matches_v2():
    """A cross-kind match (result<->concept) may never be labelled exact."""
    matches = load_jsonl("data/alignment/ernst_judson_v2/matches.jsonl")
    ec = {c["id"]: c for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}
    jc = {}
    for p in ("data/concepts/concepts.jsonl", "data/concepts/ring_concepts.jsonl"):
        if (ROOT / p).exists():
            for c in load_jsonl(p):
                jc[c["id"]] = c
    violations = []
    for m in matches:
        if m["judson_concept_id"] == "none" or m["label"] != "exact":
            continue
        ek = ec.get(m["ernst_concept_id"], {}).get("kind")
        jk = jc.get(m["judson_concept_id"], {}).get("kind")
        if ek and jk and ek != jk:
            violations.append((m["ernst_concept_id"], m["judson_concept_id"], ek, jk))
    assert not violations, f"exact cross-kind matches: {violations}"


# ---------- 2. builds_toward is never counted as a match --------------------

def test_builds_toward_not_counted_as_match():
    """builds_toward links live in their own file/field, never in matches."""
    matches = load_jsonl("data/alignment/ernst_judson_v2/matches.jsonl")
    for m in matches:
        assert m["label"] in ("exact", "partial", "more_general", "more_specific", "reformulated", "none"), m
        assert "inherits" not in json.dumps(m).lower() or m.get("match_type") != "inheritance"
    bt_path = ROOT / "data/alignment/ernst_judson_v2/builds_toward.jsonl"
    assert bt_path.exists(), "builds_toward links must exist as a separate artifact"
    bt = load_jsonl("data/alignment/ernst_judson_v2/builds_toward.jsonl")
    assert len(bt) > 0, "expected builds_toward links from sequence problems"
    # no builds_toward source appears as a matched row purely because of it
    bt_srcs = {b["problem_concept_id"] for b in bt}
    matched = {m["ernst_concept_id"] for m in matches if m["label"] != "none"}
    for b in bt:
        row = next(m for m in matches if m["ernst_concept_id"] == b["problem_concept_id"])
        # the problem's own match must stand on its own: its justification must
        # not reference inheritance
        assert "inherit" not in (row.get("justification") or "").lower(), row


# ---------- 3. no placeholder text in any justification ---------------------

def test_no_placeholder_text_in_justifications():
    pats = [r"\bcheck\b", r"TODO", r"at assembly", r"\bverify\b", r"FIXME",
            r"\bconfirm\b", r"exact mathlib name"]
    rx = re.compile("|".join(pats), re.I)
    bad = []
    for path in ("data/alignment/ernst_v2/alignment.jsonl",
                 "data/alignment/rings_v1.2/alignment.jsonl",
                 "data/alignment/v3.1/alignment.jsonl"):
        for r in load_jsonl(path):
            just = r.get("justification") or ""
            if rx.search(just):
                bad.append((path, r["judson_concept_id"], just[:90]))
    assert not bad, f"placeholder justifications: {bad}"


# ---------- 4. hypothesis audit present; flagged can't be verified_full -----

def test_hypothesis_audit_present_and_flagged_not_full():
    import sys
    sys.path.insert(0, str(ROOT / "extract/alignment"))
    from check_specs_ernst import HYPOTHESIS_AUDIT, CHECK_STATUS, SPECS, WITNESSES

    checked = set(SPECS) | set(WITNESSES)
    for cid in checked:
        assert cid in HYPOTHESIS_AUDIT, f"no hypothesis audit for {cid}"
        audit = HYPOTHESIS_AUDIT[cid]
        assert audit["lean_hypotheses"], f"empty audit for {cid}"
        assert "note" in audit and audit["note"], f"no audit note for {cid}"
    for cid, status in CHECK_STATUS.items():
        audit = HYPOTHESIS_AUDIT.get(cid, {})
        flags = audit.get("flags", [])
        unresolved = [f for f in flags if "RESOLVED" not in audit.get("note", "")]
        if unresolved:
            assert status != "verified_full", (
                f"{cid}: flagged ({unresolved}) but status {status}")
    # the rows in the alignment carry the audit
    rows = {r["judson_concept_id"]: r for r in load_jsonl("data/alignment/ernst_v2/alignment.jsonl")}
    for cid in CHECK_STATUS:
        assert rows[cid].get("hypothesis_audit"), f"alignment row missing audit for {cid}"


# ---------- 5. same lean status vocabulary across sources -------------------

def test_lean_status_vocabulary_consistent():
    allowed = {"verified_full", "verified_partial", "failed", "not_formalised", "not_applicable"}
    for path in ("data/alignment/ernst_v2/alignment.jsonl",
                 "data/alignment/rings_v1.2/alignment.jsonl",
                 "data/alignment/v3.1/alignment.jsonl"):
        bad = set()
        for r in load_jsonl(path):
            v = r.get("lean_verified")
            if v is not None and v not in allowed:
                bad.add(v)
        assert not bad, f"{path}: nonstandard statuses {bad}"


# ---------- 6. every rate in the scores files has a null --------------------

def test_every_rate_has_a_null():
    """Convention: any key ending in _rate or named rate/confirmation in a
    scores summary must have a sibling key with suffix _null or null_mean."""
    def scan(obj, path, problems, file):
        if isinstance(obj, dict):
            keys = set(obj)
            for k in keys:
                v = obj[k]
                if isinstance(v, (int, float)) and ("rate" in k or k == "confirmation"):
                    has_null = any("null" in other for other in keys if other != k) or \
                               any(k.replace("rate", "null") in other or "null" in other for other in keys)
                    # sibling null: same dict contains a null key
                    if not any("null" in other for other in keys):
                        problems.append(f"{file}:{path}/{k}")
                scan(v, f"{path}/{k}", problems, file)
        elif isinstance(obj, list):
            for i, v in enumerate(obj):
                scan(v, f"{path}[{i}]", problems, file)
    # Grandfathered frozen artifacts (Brief 3-5 outputs, immutable by the
    # project ground rules). The null-pairing rule applies FROM BRIEF 6 ON:
    # any new scores file must pair every rate with a null.
    grandfathered = {
        "data/scores/book_agreement/summary.json",
        "data/scores/scores.json",
        "data/scores/ernst/scores.json",
        "data/scores/ernst/conf85/scores.json",
        "data/scores/rings_v1/all/scores.json",
        "data/scores/rings_v1/conf85/scores.json",
        "data/scores/rings_v1/cross_breakdown.json",
        "data/scores/rings_v1/leanfull/scores.json",
        "data/scores/rings_v1.2/all/scores.json",
        "data/scores/rings_v1.2/conf85/scores.json",
        "data/scores/rings_v1.2/leanfull/scores.json",
        "data/scores/v3/all/scores.json",
        "data/scores/v3/conf85/scores.json",
        "data/scores/v3/lean/scores.json",
        "data/scores/v3.1/all/scores.json",
        "data/scores/v3.1/conf85/scores.json",
        "data/scores/v3.1/leanfull/scores.json",
    }
    problems = []
    for p in (ROOT / "data/scores").rglob("*.json"):
        rel = str(p.relative_to(ROOT)).replace("\\", "/")
        if rel in grandfathered:
            continue
        try:
            scan(json.loads(p.read_text(encoding="utf-8")), "", problems, rel)
        except json.JSONDecodeError:
            continue  # jsonl-format files misnamed .json are not summary files
    assert not problems, f"rates without nulls: {problems[:10]}"


# ---------- 7. ernst v2 coverage enforcement --------------------------------

def test_ernst_v2_coverage_enforcement():
    rows = load_jsonl("data/alignment/ernst_v2/alignment.jsonl")
    ec = {c["id"]: c for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}
    violations = []
    for r in rows:
        if r["label"] == "none" or ec.get(r["judson_concept_id"], {}).get("kind") != "result":
            continue
        cov = r.get("coverage")
        assert cov, f"{r['judson_concept_id']}: aligned result row missing coverage"
        nulls = sum(1 for c in cov["claims"] if c["realization"] is None)
        if nulls == len(cov["claims"]):
            violations.append((r["judson_concept_id"], "all-null but aligned"))
        elif nulls > 0 and r["label"] not in ("none", "partial"):
            violations.append((r["judson_concept_id"], f"{nulls} null claims but label {r['label']}"))
    assert not violations, violations


# ---------- 8. the ring first-iso witness is faithful -----------------------

def test_ring_first_iso_witness_has_no_surjectivity():
    text = (ROOT / "lean/ernst_checks/ernst-ring-first-isomorphism-theorem__witness.lean").read_text(encoding="utf-8")
    assert "Surjective" not in text, "witness still carries the unfaithful surjectivity hypothesis"
    assert "quotientKerEquivRange" in text
    # and the source statement comment is present
    assert "ker" in text.split("theorem check")[0], "witness missing the source-statement comment"
    m = re.search(r"-- Ernst \([^)]+\): (.+)", text)
    assert m and len(m.group(1)) > 30, "witness comment does not carry the Ernst statement"


def test_witness_files_carry_source_statements():
    for f in (ROOT / "lean/ernst_checks").glob("*__witness.lean"):
        text = f.read_text(encoding="utf-8")
        m = re.search(r"-- Ernst \([^)]+\): (.+)", text)
        assert m and len(m.group(1).strip()) > 30, f"{f.name}: empty witness comment"


# ---------- 9. detector inclusion rule v2 fixtures (A5) ---------------------

def test_detector_inclusion_fixtures():
    import sys
    sys.path.insert(0, str(ROOT / "extract"))
    from bridges.inclusion_v2 import detector_included

    universe = 20000
    rng_a = set(range(0, 100))          # detector A top100: ids 0..99
    # condition 1: fails its own null -> excluded regardless of overlap
    r = detector_included(False, rng_a, [rng_a], universe)
    assert not r["included"] and "null" in r["reason"]

    # condition 2: passes null, chance-level overlap -> excluded
    chance_b = set(range(5000, 5100))   # disjoint from A: overlap 0
    r = detector_included(True, rng_a, [chance_b], universe)
    assert not r["included"], r

    # both conditions: passes null, heavy overlap -> included
    heavy_b = set(list(range(0, 60)) + list(range(200, 240)))  # overlap 60
    r = detector_included(True, rng_a, [heavy_b], universe)
    assert r["included"], r
    assert r["best_overlap"] == 60

    # boundary: overlap with the SECOND passing detector counts too
    r = detector_included(True, rng_a, [chance_b, heavy_b], universe)
    assert r["included"], r
