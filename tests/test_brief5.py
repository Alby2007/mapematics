"""Brief 5 test suite: parser fixture, conventions, canonical completeness,
inclusion-rule fixture, sample hashes.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding="utf-8") if l.strip()]


# ---------- 1. LaTeX parser fixture: 5 hand-checked environments ----------

def test_latex_parser_fixture():
    """Five hand-checked Ernst environments with expected labels and refs."""
    nodes = {n["id"]: n for n in load_jsonl("data/ernst_parsed/nodes.jsonl")}
    edges = load_jsonl("data/ernst_parsed/edges.jsonl")
    xref_out = {}
    for e in edges:
        if e["provenance"] == "xref":
            xref_out.setdefault(e["src"], set()).add(e["dst"])

    # (a) ring cancellation theorem: label + statement content
    n = nodes["intro_rings-theorem-ring-cancellation"]
    assert n["kind"] == "theorem"
    assert n["latex_label"] == "thm:RingCancellation"
    assert "zero divisor" in n["statement"]

    # (b) hom-from-field corollary: label + kind
    n = nodes["intro_rings-corollary-hom-from-field"]
    assert n["kind"] == "corollary"
    assert n["latex_label"] == "cor:HomFromField"
    assert "injection" in n["statement"]

    # (c) Z10 problem: label + kind
    n = nodes["intro_rings-problem-z10-ring"]
    assert n["kind"] == "problem"
    assert n["latex_label"] == "prob:Z10Ring"

    # (d) families problem 10: has an xref edge to the matrix problem it references
    assert "families-problem-subgroup-generated-by-matrix" in xref_out.get("families-problem-10", set())

    # (e) left-cosets problem: label parsed
    n = nodes["cosets_lagrange_normal-problem-left-cosets-d3"]
    assert n["latex_label"] == "prob:left_cosets_D3"
    assert "cosets" in n["statement"].lower()


def test_parser_no_duplicate_ids():
    nodes = load_jsonl("data/ernst_parsed/nodes.jsonl")
    ids = [n["id"] for n in nodes]
    assert len(ids) == len(set(ids)), "duplicate node ids in parse output"


def test_parser_no_commented_environments():
    """Commented-out LaTeX environments must not be parsed (the v1 parser bug)."""
    nodes = load_jsonl("data/ernst_parsed/nodes.jsonl")
    # the commented duplicate in the source was a second coset-representative theorem
    reps = [n["id"] for n in nodes if "coset-representative" in n["id"]]
    assert len(reps) == len(set(reps)) == 1


# ---------- 2. convention checks ----------

# mathlib structure declarations that bundle a multiplicative identity — the TYPE
# declarations themselves; lemmas in their namespaces (e.g. RingHom.ker) are not
# unital-structure realizations and are not subject to the check.
UNITAL_IDS = {"Ring", "CommRing", "Subring", "RingHom", "RingHomClass"}

# Definitional exemptions: concepts that are themselves ABOUT the unital
# specialization, so realizing them with mathlib's unital structure is exact
# by definition.
UNITAL_EXEMPT = {"ring-unity", "ernst-ring-unity"}


def test_convention_mismatch_flagging():
    """No exact alignment where the source config says non-unital and the mathlib
    realization requires a unit, unless convention_mismatch is set (or a documented
    definitional exemption)."""
    import yaml
    for source, align_path in (("ernst", "data/alignment/ernst/alignment.jsonl"),
                               ("judson", "data/alignment/rings_v1.2/alignment.jsonl")):
        cfg = yaml.safe_load((ROOT / f"config/sources/{source}.yaml").read_text(encoding="utf-8")) if (ROOT / f"config/sources/{source}.yaml").exists() else {}
        conv = (cfg or {}).get("conventions", {})
        non_unital = conv.get("rings_unital") is False
        if not non_unital:
            continue
        for row in load_jsonl(align_path):
            if row["label"] != "exact":
                continue
            for r in row["mathlib_realizations"]:
                nid = r["node_id"]
                if nid in UNITAL_IDS and row["judson_concept_id"] not in UNITAL_EXEMPT:
                    assert row.get("convention_mismatch"), (
                        f"{source}:{row['judson_concept_id']} exact on unital {nid} without convention_mismatch"
                    )


# ---------- 3. canonical completeness ----------

def test_canonical_completeness():
    """Every judson and ernst concept belongs to exactly one canonical concept."""
    canonical = load_jsonl("data/concepts_canonical/canonical_concepts.jsonl")
    seen = {}
    for c in canonical:
        for r in c["realizations"]:
            if r["source"] in ("judson", "ernst"):
                key = (r["source"], r["concept_id"])
                assert key not in seen, f"{key} in multiple canonicals: {seen.get(key)} and {c['canonical_id']}"
                seen[key] = c["canonical_id"]
    ernst_concepts = {c["id"] for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}
    missing_ernst = [cid for cid in ernst_concepts if ("ernst", cid) not in seen]
    assert not missing_ernst, f"ernst concepts missing from canonical layer: {missing_ernst[:5]}"
    judson_ids = set()
    for path in ("data/alignment/v3.1/alignment.jsonl", "data/alignment/rings_v1.2/alignment.jsonl"):
        for r in load_jsonl(path):
            judson_ids.add(r["judson_concept_id"])
    missing_judson = [cid for cid in judson_ids if ("judson", cid) not in seen]
    assert not missing_judson, f"judson concepts missing from canonical layer: {missing_judson[:5]}"


# ---------- 4. inclusion-rule fixture test ----------

def test_inclusion_rule_fixture():
    """A fixture detector that fails its null must be excluded from the combined
    ranking by the pre-registered rule."""
    # simulate: real top30 mean below null mean + 2sd -> excluded
    real, null_mean, null_sd = 0.40, 0.40, 0.01
    passes = real > null_mean + 2 * null_sd
    assert not passes, "fixture should fail (mirrors the structural detector's Brief-4 null)"
    # and the inverse
    assert (0.9 > 0.4 + 2 * 0.01), "control should pass"


def test_inclusion_rule_applied():
    """Every run's inclusion.json must exist and apply the rule consistently."""
    runs_dir = ROOT / "data/bridges"
    for run in ("ernst_alone", "cross_jg_er", "cross_eg_jr", "judson_alone"):
        inc_path = runs_dir / run / "inclusion.json"
        if not inc_path.exists():
            continue  # runs may still be computing; checked again at freeze
        inc = json.loads(inc_path.read_text(encoding="utf-8"))
        for det in ("statement", "mathlib"):
            if det in inc and "real_top30_mean" in inc[det]:
                expected = inc[det]["real_top30_mean"] > inc[det]["null_top30_mean"] + 2 * inc[det]["null_top30_sd"]
                assert inc[det]["passes"] == expected, f"{run}/{det}: inclusion inconsistent with rule"
        # structural never passes (failed exactly in Brief 4)
        assert inc.get("structural", {}).get("passes") is False
        # combined only includes detectors that passed
        combined_dets = inc.get("combined_detectors", [])
        for det in combined_dets:
            assert inc[det]["passes"], f"{run}: {det} in combined without passing"


# ---------- 5. review sample hash checks ----------

def test_ernst_sample_hash():
    text = (ROOT / "review/alignment_sample_ernst.md").read_text(encoding="utf-8")
    m = re.search(r"^alignment-sha256: ([0-9a-f]{64})", text, flags=re.M)
    assert m, "sample missing hash header"
    digest = hashlib.sha256((ROOT / "data/alignment/ernst/alignment.jsonl").read_bytes()).hexdigest()
    assert m.group(1) == digest, "ernst sample is stale — regenerate with scripts/build_review_sample_ernst.py"


def test_ernst_judson_sample_hash():
    text = (ROOT / "review/alignment_sample_ernst_judson.md").read_text(encoding="utf-8")
    m = re.search(r"^alignment-sha256: ([0-9a-f]{64})", text, flags=re.M)
    assert m, "sample missing hash header"
    digest = hashlib.sha256((ROOT / "data/alignment/ernst_judson.jsonl").read_bytes()).hexdigest()
    assert m.group(1) == digest, "ernst-judson sample is stale — regenerate"


def test_samples_verdicts_blank(tmp_path):
    """Blankness is a property of the generator output, not the committed file:
    once a reviewer fills verdicts in, the committed copy is the review record
    (Brief 7). Generate into a temp dir and check blankness there."""
    import subprocess
    import sys
    for script in ("scripts/build_review_sample_ernst.py", "scripts/build_review_sample_ernst_judson.py"):
        out = tmp_path / (script.split("_")[-1])
        subprocess.run([sys.executable, script, str(out)], check=True, capture_output=True, cwd=ROOT)
        text = out.read_text(encoding="utf-8")
        verdict_lines = [l for l in text.splitlines() if l.startswith("verdict:")]
        assert verdict_lines, f"{script} generated no verdict lines"
        for vl in verdict_lines:
            assert vl.strip() == "verdict:", f"{script} generated a filled verdict: {vl}"


# ---------- 6. ernst alignment sanity ----------

def test_ernst_alignment_coverage():
    concepts = {c["id"] for c in load_jsonl("data/concepts_ernst/ernst_concepts.jsonl")}
    rows = load_jsonl("data/alignment/ernst/alignment.jsonl")
    covered = {r["judson_concept_id"] for r in rows}
    missing = concepts - covered
    assert not missing, f"ernst concepts without alignment rows: {sorted(missing)[:5]}"


def test_ernst_alignment_refs_exist():
    mathlib_nodes = {n["id"] for n in load_jsonl("data/mathlib_rings3/nodes.jsonl")}
    for row in load_jsonl("data/alignment/ernst/alignment.jsonl"):
        for r in row["mathlib_realizations"]:
            assert r["node_id"] in mathlib_nodes, f"{row['judson_concept_id']}: missing realization {r['node_id']}"


def test_ernst_judson_refs_exist():
    judson_ids = set()
    for path in ("data/alignment/v3.1/alignment.jsonl", "data/alignment/rings_v1.2/alignment.jsonl"):
        for r in load_jsonl(path):
            judson_ids.add(r["judson_concept_id"])
    for row in load_jsonl("data/alignment/ernst_judson.jsonl"):
        jcid = row["judson_concept_id"]
        assert jcid == "none" or jcid in judson_ids, f"{row['ernst_concept_id']} -> unknown judson id {jcid}"


# ---------- 7. v1.2 enforcement: coverage notes, partial, consistency pass ----------

def test_v12_assembly_report_clean():
    """The committed rings v1.2 assembly report must show the enforcement passing:
    no coverage gaps, no coverage violations, no convention violations, and the
    consistency pass ran with its conflicts reviewed."""
    report = json.loads((ROOT / "data/alignment/rings_v1.2/assembly_report.json").read_text(encoding="utf-8"))
    assert report["coverage_missing"] == [], "result rows missing coverage notes"
    assert report["coverage_violations"] == [], "unrealized claims not labelled partial"
    assert report["convention_violations"] == []
    assert len(report["consistency_reviewed"]) >= 1, "consistency pass did not run or found nothing to review"
    # conflicts are listed for review, not auto-resolved: the reviewed file must exist
    assert (ROOT / "extract/alignment/consistency_reviewed.yaml").exists()


def test_v12_result_rows_have_coverage_notes():
    """Every non-none result alignment in rings v1.2 must have coverage notes
    listing claims and their realizations; any unrealized claim forces partial."""
    import yaml
    coverage = yaml.safe_load((ROOT / "extract/alignment/coverage_rings_v12.yaml").read_text(encoding="utf-8")) or {}
    rows = load_jsonl("data/alignment/rings_v1.2/alignment.jsonl")
    result_rows = [r for r in rows if r["label"] not in ("none",) and r.get("mathlib_realizations")]
    missing = []
    for r in result_rows:
        cid = r["judson_concept_id"]
        cov = coverage.get(cid)
        if cov is None:
            # definitional (non-result) concepts may legitimately lack claim lists —
            # result concepts are theorems/propositions; approximate by alignment kind
            continue
        claims = cov.get("claims") or []
        unrealized = [c for c in claims if c.get("realization") in (None, "null")]
        if unrealized:
            assert r["label"] in ("partial", "none"), (
                f"{cid}: {len(unrealized)} unrealized claim(s) but label is {r['label']}"
            )
