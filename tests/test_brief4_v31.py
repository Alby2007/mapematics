"""Brief 4 Part A tests: v3.1 verified-split, coverage notes, A1-A3 rules,
pipeline byte-reproduction."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[1]
V31 = ROOT / "data/alignment/v3.1"

STATUSES = {"verified_full", "verified_partial", "failed", "not_formalised", "not_applicable"}
STATING_KINDS = {"theorem", "instance", "boundary"}


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


@pytest.fixture(scope="module")
def alignment():
    return load_jsonl(V31 / "alignment.jsonl")


@pytest.fixture(scope="module")
def coverage():
    return {r["judson_concept_id"]: r for r in load_jsonl(V31 / "coverage.jsonl")}


@pytest.fixture(scope="module")
def lean_rows():
    return load_jsonl(ROOT / "data/alignment/v3/lean_checks.jsonl")


def test_lean_status_vocabulary(alignment):
    for row in alignment:
        assert row["lean_verified"] in STATUSES, row["judson_concept_id"]
        assert row["lean_verified"] != "verified", "legacy unsplit status must not survive in v3.1"


def test_verified_full_requires_full_coverage(alignment, coverage, lean_rows):
    for row in alignment:
        if row["lean_verified"] != "verified_full":
            continue
        cid = row["judson_concept_id"]
        cov = coverage[cid]
        assert all(c["part"] is not None for c in cov["claims"]), f"{cid}: full status with unformalised claim"
        verified_parts = {int(r.get("part", "1")) for r in lean_rows
                          if r["concept_id"] == cid and r["status"] == "verified"}
        for c in cov["claims"]:
            assert int(c["part"]) in verified_parts, f"{cid}: claim '{c['text'][:40]}' part {c['part']} not verified"


def test_known_partial_concepts(alignment):
    """The review-flagged partial verifications must be partial, not full."""
    status = {r["judson_concept_id"]: r["lean_verified"] for r in alignment}
    assert status["isomorph-theorem-1"] == "verified_partial"
    assert status["third-sylow-theorem"] == "verified_partial"
    assert status["isomorph-theorem-5"] == "verified_partial"
    assert status["lagrange-theorem"] == "verified_partial"  # index equality unformalised
    assert status["sylow-theorem-commutator-subgroup-theorem"] == "verified_partial"  # abelian quotient unformalised


def test_a1_verified_rows_have_lemmas(lean_rows):
    for r in lean_rows:
        if r["status"] == "verified":
            assert r.get("lemma") or r.get("lemma_principal"), f"{r['concept_id']} part {r.get('part')} no lemma"


def test_a2_result_concepts_have_stating_realizations(alignment):
    nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib/nodes.jsonl")}
    concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts/v3.1/concepts.jsonl")}
    for row in alignment:
        c = concepts.get(row["judson_concept_id"])
        if not c or c["kind"] != "result" or row["label"] == "none":
            continue
        stating = any(
            (nodes.get(r["node_id"]) or {}).get("kind") in STATING_KINDS
            or "Equiv" in r["node_id"] or "OrderIso" in r["node_id"]
            for r in row["mathlib_realizations"]
        )
        if not stating:
            definitional = row["label"] == "reformulated" and (
                "definitional" in row["justification"].lower()
                or "structure operation" in row["justification"].lower()
                or "instance-level" in row["justification"].lower()
            )
            assert definitional, f"{row['judson_concept_id']}: result concept with only bare-structure realizations"


def test_a3_absence_claims_have_evidence(alignment):
    import re
    evidence_ids = {e["judson_concept_id"] for e in load_jsonl(V31 / "evidence.jsonl")}
    patterns = [r"not in mathlib", r"no standalone", r"out of scope", r"not collected",
                r"mathlib lacks", r"does not define", r"no named", r"not as this exact",
                r"not a separately stated", r"no direct", r"outside (the|our) (extraction )?scope"]
    nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/mathlib/nodes.jsonl")}
    for row in alignment:
        low = row["justification"].lower()
        hits = [p for p in patterns if re.search(p, low)]
        if not hits:
            continue
        scope_only = all(re.search(r"scope|boundary", h) for h in hits)
        kinds = {(nodes.get(r["node_id"]) or {}).get("kind") for r in row["mathlib_realizations"]}
        boundary_backed = scope_only and "boundary" in kinds and ("boundary" in low or "scope" in low)
        assert boundary_backed or row["judson_concept_id"] in evidence_ids, \
            f"{row['judson_concept_id']}: absence claim without evidence record"


def test_review_corrections_applied(alignment):
    """The six wrong items from the v3 review must be fixed."""
    rows = {r["judson_concept_id"]: r for r in alignment}
    assert rows["cyclic-theorem-cyclic-orders"]["label"] == "more_general"
    assert rows["cosets-lemma-theorem-1"]["label"] == "partial"
    assert rows["actions-lemma-gset"]["label"] == "exact"
    reals = {x["node_id"] for x in rows["actions-lemma-gset"]["mathlib_realizations"]}
    assert "MulAction.stabilizerEquivStabilizerOfOrbitRel" in reals
    reals = {x["node_id"] for x in rows["normal-theorem-normal-equivalents"]["mathlib_realizations"]}
    assert "Subgroup.Normal" not in reals, "bare definition must be replaced by lemmas"
    assert "Subgroup.Normal.conj_mem" in reals
    reals = {x["node_id"] for x in rows["permute-lemma-identity-even-trans"]["mathlib_realizations"]}
    assert "Equiv.Perm.sign_prod_list_swap" in reals
    reals = {x["node_id"] for x in rows["permute-theorem-1"]["mathlib_realizations"]}
    assert "Equiv.Perm.permGroup" in reals


def test_minor_notes_applied(alignment):
    rows = {r["judson_concept_id"]: r for r in alignment}
    assert "Subgroup.zpowers_le" in {x["node_id"] for x in rows["cyclic-theorem-subgroup"]["mathlib_realizations"]}
    assert "Subgroup.card_mul_index" in {x["node_id"] for x in rows["lagrange-theorem"]["mathlib_realizations"]}
    assert "MulAction.index_stabilizer" in {x["node_id"] for x in rows["orbit-stabilizer-theorem"]["mathlib_realizations"]}
    assert "mul_assoc" in {x["node_id"] for x in rows["associative"]["mathlib_realizations"]}
    assert "MonoidHom.normal_ker" in {x["node_id"] for x in rows["first-isomorphism-theorem"]["mathlib_realizations"]}
    assert "MulEquiv.refl" in {x["node_id"] for x in rows["isomorph-theorem-5"]["mathlib_realizations"]}
    assert rows["cyclic-subgroup"]["label"] == "exact"


@pytest.mark.slow
def test_pipeline_byte_reproduction():
    """Re-running the group theory pipeline must reproduce v3.1 outputs byte for byte."""
    files = [
        "data/alignment/v3.1/alignment.jsonl",
        "data/alignment/v3.1/coverage.jsonl",
        "data/concepts/v3.1/concepts.jsonl",
        "data/scores/v3.1/all/scores.json",
    ]
    before = {f: hashlib.sha256((ROOT / f).read_bytes()).hexdigest() for f in files}
    result = subprocess.run(
        [sys.executable, "-m", "extract.pipeline", "--discipline", "config/disciplines/group_theory.yaml"],
        cwd=ROOT, capture_output=True, text=True, timeout=600,
    )
    assert result.returncode == 0, result.stderr[-500:]
    after = {f: hashlib.sha256((ROOT / f).read_bytes()).hexdigest() for f in files}
    assert before == after, f"pipeline not byte-reproducible: {[(f) for f in files if before[f] != after[f]]}"
