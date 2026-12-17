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
        # the null model's own rates ARE nulls; they cannot and need not
        # carry nulls themselves
        if "null" in path:
            return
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


# ---------- Part B/C additions: fields pipeline ------------------------------

def test_fields_hypothesis_audit_complete():
    import sys
    sys.path.insert(0, str(ROOT / "extract/alignment"))
    from check_specs_fields import HYPOTHESIS_AUDIT, CHECK_STATUS, SPECS, WITNESSES

    checked = set(SPECS) | set(WITNESSES)
    for cid in checked:
        assert cid in HYPOTHESIS_AUDIT, f"no hypothesis audit for {cid}"
        audit = HYPOTHESIS_AUDIT[cid]
        assert audit["lean_hypotheses"], f"empty audit for {cid}"
        assert audit["source_conditions"], f"empty source conditions for {cid}"
        assert "note" in audit and audit["note"], f"no audit note for {cid}"
    for cid, status in CHECK_STATUS.items():
        audit = HYPOTHESIS_AUDIT.get(cid, {})
        flags = audit.get("flags", [])
        unresolved = [f for f in flags if "RESOLVED" not in audit.get("note", "")]
        if unresolved:
            assert status != "verified_full", (
                f"{cid}: flagged ({unresolved}) but status {status}")


def test_fields_lean_vocabulary_and_compile_consistency():
    allowed = {"verified_full", "verified_partial", "failed", "not_formalised", "not_applicable"}
    rows = {r["judson_concept_id"]: r for r in load_jsonl("data/alignment/fields_v1/alignment.jsonl")}
    bad = set()
    for r in rows.values():
        v = r.get("lean_verified")
        if v is not None and v not in allowed:
            bad.add(v)
    assert not bad, f"nonstandard lean statuses in fields alignment: {bad}"
    # compile reality: every row claiming verified_full/partial has its checks
    # verified in the merged compile results, and the lemma names the realization
    checks = {}
    for r in load_jsonl("data/alignment/fields_v1/lean_checks_merged.jsonl"):
        checks.setdefault(r["concept_id"], []).append(r)
    for cid, row in rows.items():
        if row.get("lean_verified") in ("verified_full", "verified_partial"):
            assert cid in checks, f"{cid}: claims {row['lean_verified']} but no compile record"
            assert all(c["status"] == "verified" for c in checks[cid]), (
                f"{cid}: compile not verified: {[(c['part'], c['status']) for c in checks[cid]]}")
            assert all(c.get("lemma") for c in checks[cid]), f"{cid}: verified without naming the closing lemma"


def test_fields_witness_files_carry_source_statements():
    import re
    for f in (ROOT / "lean/fields_checks").glob("*witness*.lean"):
        text = f.read_text(encoding="utf-8")
        comments = [ln for ln in text.splitlines() if ln.startswith("--")]
        assert any("Judson" in c and len(c) > 40 for c in comments), (
            f"{f.name}: witness file missing the source statement comment")


def test_fields_sample_hash_pinned():
    import re as re_
    text = (ROOT / "review/alignment_sample_fields.md").read_text(encoding="utf-8")
    m = re_.search(r"alignment-sha256: ([0-9a-f]{64})", text)
    assert m, "sample missing the hash pin"
    import hashlib
    digest = hashlib.sha256((ROOT / "data/alignment/fields_v1/alignment.jsonl").read_bytes()).hexdigest()
    assert m.group(1) == digest, "sample hash does not match the current alignment — regenerate the sample"
    n_items = len(re_.findall(r"^## \d+\.", text, flags=re_.M))
    assert n_items == 40, f"expected 40 items, found {n_items}"


def test_freshly_generated_samples_are_blank(tmp_path):
    """Blankness is a property of the generator output, not the committed file:
    once a reviewer fills verdicts in, the committed copy is the record of the
    review (Brief 7). Generate into a temp dir and check blankness there."""
    import re as re_
    import subprocess
    import sys
    out = tmp_path / "fields_sample.md"
    subprocess.run(
        [sys.executable, "scripts/build_review_sample_fields.py", str(out)],
        check=True, capture_output=True, cwd=ROOT,
    )
    text = out.read_text(encoding="utf-8")
    verdict_lines = [l for l in text.splitlines() if l.startswith("verdict:")]
    assert verdict_lines, "generated sample has no verdict lines"
    for vl in verdict_lines:
        assert vl.strip() == "verdict:", f"generated verdict not blank: {vl}"
    n_items = len(re_.findall(r"^## \d+\.", text, flags=re_.M))
    assert n_items == 40, f"expected 40 items, found {n_items}"

    out2 = tmp_path / "ejv2_sample.md"
    subprocess.run(
        [sys.executable, "-m", "extract.alignment.gen_sample_ernst_judson_v2", str(out2)],
        check=True, capture_output=True, cwd=ROOT,
    )
    text2 = out2.read_text(encoding="utf-8")
    for vl in [l for l in text2.splitlines() if l.startswith("verdict:")]:
        assert vl.strip() == "verdict:", f"generated ejv2 verdict not blank: {vl}"


def test_fields_alignment_no_placeholders():
    for r in load_jsonl("data/alignment/fields_v1/alignment.jsonl"):
        just = (r.get("justification") or "").lower()
        for pat in ("todo", "at assembly", "fixme", "exact mathlib name"):
            assert pat not in just, f"{r['judson_concept_id']}: placeholder '{pat}' in justification"


def test_fields_coverage_enforcement():
    rows = load_jsonl("data/alignment/fields_v1/alignment.jsonl")
    concepts = {c["id"]: c for c in load_jsonl("data/concepts_fields/judson_concepts.jsonl")}
    full = {"exact", "reformulated", "more_general"}
    for r in rows:
        cid = r["judson_concept_id"]
        kind = concepts.get(cid, {}).get("kind")
        if r["label"] == "none" or kind != "result":
            continue
        cov = r.get("coverage")
        assert cov, f"{cid}: result-kind non-none row missing coverage"
        claims = cov["claims"]
        nulls = sum(1 for cl in claims if cl.get("realization") is None)
        if nulls == len(claims):
            raise AssertionError(f"{cid}: all claims unrealized but label {r['label']}")
        if r["label"] in full:
            assert nulls == 0, f"{cid}: {nulls} unrealized claims but full label {r['label']}"


def test_cross_discipline_breakdown_has_nulls():
    import json
    data = json.loads((ROOT / "data/scores/fields_v1/cross_discipline.json").read_text(encoding="utf-8"))
    for pair, rec in data.items():
        for relation in ("statement", "proof", "either_relation"):
            r = rec[relation]
            if r["rate_hop1"] is not None:
                assert r["null_hop1"] is not None, f"{pair}/{relation}: hop-1 rate without null"
            if r["rate_hop3"] is not None:
                assert r["null_hop3"] is not None, f"{pair}/{relation}: hop-3 rate without null"


def test_correspondence_outputs_exist_and_ranked():
    rows = load_jsonl("data/bridges/correspondences_combined.jsonl")
    assert rows, "no correspondence ranking"
    scores = [r["score"] for r in rows]
    assert scores == sorted(scores, reverse=True), "combined ranking not sorted by score"
    for r in rows[:20]:
        assert r["n_disciplines"] >= 2, f"{r['key']}: top-20 entry spans fewer than 2 disciplines"
        assert r["forms"], f"{r['key']}: no correspondence form recorded"
    # both signal files exist per the brief
    assert (ROOT / "data/bridges/correspondences_textbook.jsonl").exists()
    assert (ROOT / "data/bridges/correspondences_mathlib.jsonl").exists()


def test_atlas_dataset_three_bridge_types():
    import json
    data = json.loads((ROOT / "viewer/data/atlas.json").read_text(encoding="utf-8"))
    types = {l["type"] for l in data["links"]}
    # Brief 7 adds 'prediction' as a fourth link type; the three Brief 6
    # bridge types must all remain present and no other types may appear
    assert {"dependency", "analogy", "correspondence"} <= types, f"atlas missing bridge types: {types}"
    # Brief 10 adds order_bridge as a fifth link type; Brief 11 adds generalisation_outcome as a sixth
    # Brief 12 adds census_outcome as a seventh
    assert types <= {"dependency", "analogy", "correspondence", "prediction", "order_bridge", "generalisation_outcome", "census_outcome"}, f"unexpected link types: {types}"
    for n in data["nodes"]:
        # Brief 9 adds order_theory as a fifth discipline cluster plus
        # cross-cutting generalisation/boundary nodes
        assert n["discipline"] in {"group_theory", "ring_theory", "field_theory", "linear_algebra",
                                   "order_theory", "cross-cutting"}
    # links carry evidence where the link type provides it; boundary/generalisation
    # nodes added in Brief 9 are exempt
    for l in data["links"]:
        assert l.get("evidence"), f"link {l['src']}->{l['dst']} has no evidence"
