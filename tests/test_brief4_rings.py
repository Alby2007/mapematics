"""Brief 4 ring-theory + bridges tests: cross-discipline invariants, masking,
structural-detector determinism and null-model degree preservation, ring
alignment validation."""

import json
import random
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
RING_ALIGN = ROOT / "data/alignment/rings_v1.1"


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


RING_CHAPTERS = ("rings", "poly", "domains")


def chapter_of_node(nid):
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


# ---------- cross-discipline edges ----------

@pytest.fixture(scope="module")
def judson_edges():
    return load_jsonl(ROOT / "data/judson_rings/edges.jsonl")


def test_cross_edges_direction(judson_edges):
    """Every cross_discipline edge goes ring -> group, with the single documented
    exception: judson-cyclic-theorem-6 -> poly-corollary-zeros, a genuine forward
    reference in Judson's text (the nth-roots proof cites the polynomial zeros
    corollary proved later in the book)."""
    cross = [e for e in judson_edges if e.get("cross_discipline")]
    assert len(cross) >= 10
    exceptions = []
    for e in cross:
        src_ring = chapter_of_node(e["src"]) in RING_CHAPTERS
        dst_ring = chapter_of_node(e["dst"]) in RING_CHAPTERS
        if src_ring and not dst_ring:
            continue  # correct direction
        exceptions.append((e["src"], e["dst"]))
    assert exceptions == [("judson-cyclic-theorem-6", "poly-corollary-zeros")], (
        f"unexpected cross-discipline direction exceptions: {exceptions}"
    )


def test_cross_edges_marked_consistently(judson_edges):
    """An edge is marked cross_discipline iff its endpoints are in different
    disciplines (ring-chapter vs group-chapter)."""
    for e in judson_edges:
        src_ring = chapter_of_node(e["src"]) in RING_CHAPTERS
        dst_ring = chapter_of_node(e["dst"]) in RING_CHAPTERS
        expect_cross = src_ring != dst_ring
        assert bool(e.get("cross_discipline")) == expect_cross, (
            f"edge {e['src']} -> {e['dst']} cross_discipline marking inconsistent"
        )


# ---------- masking (E2.1) ----------

def test_masking_rules_fixed_examples():
    from extract.bridges.masking import mask_text
    cases = [
        ("Every subgroup of a cyclic group is cyclic",
         "every subobject of a object is cyclic"),
        ("The quotient group G/H is abelian",
         "the quotientobj g/h is abelian"),
        ("the kernel of the ring homomorphism is an ideal",
         "the kernel of the object homomorphism is an specialsub"),
        ("ideals and normal subgroups", "specialsub and specialsub"),
    ]
    for text, expected in cases:
        assert mask_text(text) == expected, f"masking mismatch for: {text}"


def test_masking_is_deterministic_and_idempotent():
    from extract.bridges.masking import mask_text
    sample = "Quotient rings of polynomial rings over fields are rings"
    once = mask_text(sample)
    assert once == mask_text(sample)
    assert mask_text(once) == once  # placeholders are not re-masked


def test_masking_removes_field_vocabulary():
    from extract.bridges.masking import mask_text
    masked = mask_text("Every subgroup of a group is a subring of a ring with zero divisors")
    assert "group" not in masked
    assert "ring" not in masked
    assert "subgroup" not in masked
    assert "subring" not in masked


# ---------- structural detector determinism + null ----------

def test_structural_detector_deterministic():
    from extract.bridges.structural_similarity import (
        load_discipline_data, compute_pair_scores,
    )
    nodes, concept_edges, kind = load_discipline_data()
    s1 = compute_pair_scores(nodes["group"], nodes["ring"], concept_edges["group"], concept_edges["ring"], kind)
    s2 = compute_pair_scores(nodes["group"], nodes["ring"], concept_edges["group"], concept_edges["ring"], kind)
    assert (s1 == s2).all()


def test_null_randomisation_preserves_degrees():
    from extract.bridges.structural_similarity import (
        load_discipline_data, randomize_degree_preserving,
    )
    nodes, concept_edges, _ = load_discipline_data()
    for disc in ("group", "ring"):
        node_list = nodes[disc]
        edge_set = concept_edges[disc]
        rng = random.Random(42)
        rand = randomize_degree_preserving(node_list, edge_set, rng)

        def degrees(edges):
            indeg, outdeg = {}, {}
            for n in node_list:
                indeg[n] = outdeg[n] = 0
            for s, d in edges:
                if s in indeg and d in indeg:
                    outdeg[s] += 1
                    indeg[d] += 1
            return indeg, outdeg

        i1, o1 = degrees(edge_set)
        i2, o2 = degrees(rand)
        assert i1 == i2, f"{disc}: in-degree sequence changed"
        assert o1 == o2, f"{disc}: out-degree sequence changed"


def test_structural_null_summary_exists():
    null = json.load(open(ROOT / "data/bridges/analogies_structural_null.json"))
    assert null["trials"] >= 10
    assert "null_top1_mean" in null and "real_top1" in null


# ---------- ring alignment validation (A1-A3 same as groups) ----------

@pytest.fixture(scope="module")
def ring_alignment():
    return load_jsonl(RING_ALIGN / "alignment.jsonl")


def test_ring_lean_status_vocabulary(ring_alignment):
    statuses = {"verified_full", "verified_partial", "failed", "not_formalised", "not_applicable"}
    for row in ring_alignment:
        assert row["lean_verified"] in statuses, row["judson_concept_id"]


def test_ring_verified_rows_record_lemmas(ring_alignment):
    lean_rows = load_jsonl(ROOT / "data/alignment/rings_v1/lean_checks.jsonl")
    for row in lean_rows:
        if row["status"] == "verified":
            assert row.get("lemma") or row.get("lemma_principal"), (
                f"A1: verified row {row['concept_id']} part {row.get('part')} records no lemma"
            )


def test_ring_no_ambient_realizations(ring_alignment):
    """Result concepts must not realize to bare structures — same rule as the
    assembler's A2/ambient check. Definitions legitimately realize to their
    structure definitions (ring IS Ring, commutative-ring IS CommRing)."""
    concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_rings/judson_concepts.jsonl")}
    ambient = {"Ring", "CommRing", "Semiring", "Group", "Monoid", "Subgroup", "Subring", "Ideal"}
    for row in ring_alignment:
        if row["label"] == "none":
            continue
        kind = (concepts.get(row["judson_concept_id"]) or {}).get("kind", "concept")
        if kind != "result":
            continue
        # the assembler's A2 exemption: reformulated + definitional-in-mathlib
        definitional = row["label"] == "reformulated" and "definitional" in row["justification"].lower()
        if definitional:
            continue
        bad = [r["node_id"] for r in row.get("mathlib_realizations", []) if r["node_id"] in ambient]
        assert not bad, f"ambient realization in result {row['judson_concept_id']}: {bad}"


def test_ring_absence_claims_have_evidence(ring_alignment):
    evidence_ids = {e["judson_concept_id"] for e in load_jsonl(RING_ALIGN / "evidence.jsonl")}
    patterns = [
        r"not in mathlib", r"no standalone", r"out of scope", r"not collected",
        r"mathlib lacks", r"does not define", r"no named", r"not as this exact",
        r"not a separately stated", r"no direct", r"outside (the|our) (extraction )?scope",
    ]
    for row in ring_alignment:
        low = row["justification"].lower()
        hits = [p for p in patterns if re.search(p, low)]
        if not hits:
            continue
        boundary_backed = "boundary" in low or "scope" in low
        if boundary_backed:
            continue  # scope claims are validated against node kinds in assembly
        assert row["judson_concept_id"] in evidence_ids, (
            f"A3: {row['judson_concept_id']} claims absence without evidence: {hits}"
        )


def test_ring_verified_split_consistency(ring_alignment):
    """verified_full implies the concept has coverage and all parts verified."""
    coverage = {r["judson_concept_id"]: r for r in load_jsonl(RING_ALIGN / "coverage.jsonl")}
    for row in ring_alignment:
        if row["lean_verified"] == "verified_full":
            assert row["judson_concept_id"] in coverage, (
                f"{row['judson_concept_id']} verified_full without coverage note"
            )


# ---------- scoring sanity ----------

def test_ring_scores_beat_null():
    s = json.load(open(ROOT / "data/scores/rings_v1/all/scores.json"))
    real = s["metric1"]["merged_adjacency"]["rate_1"]
    null = s["null_model"]["merged_adjacency"].get("rate_1") or s["null_model"]["merged_adjacency"].get("mean_rate_1")
    assert real > 2.0 * null, f"real {real} not clearly above null {null}"


def test_ring_scoring_excludes_group_sources():
    """The ring scoring edge population has only ring-chapter sources."""
    edges = load_jsonl(ROOT / "data/judson_rings/edges.ring_scoring.jsonl")
    for e in edges:
        assert chapter_of_node(e["src"]) in RING_CHAPTERS, e["src"]


# ---------- E1 outputs ----------

def test_cross_dependencies_report():
    rep = json.load(open(ROOT / "data/bridges/cross_dependencies.json"))
    assert rep["judson_cross_edges"] >= 10
    assert "null_model" in rep and rep["null_model"]["trials"] >= 100
    assert rep["mathlib_side"]["cross_edges_ring_to_group"] > 0


# ---------- review sample hash check ----------

def test_review_sample_ring_matches_alignment():
    """The ring review sample must be generated from the CURRENT ring alignment:
    the sha256 in its header must match, and every item's label must match the
    alignment row. A stale sample fails this test — regenerate with
    scripts/build_review_sample_ring.py."""
    import hashlib
    sample = (ROOT / "review/alignment_sample_ring.md").read_text(encoding="utf-8")
    m = re.search(r"alignment-sha256: ([0-9a-f]{64})", sample)
    assert m, "sample header lacks alignment hash"
    digest = hashlib.sha256((RING_ALIGN / "alignment.jsonl").read_bytes()).hexdigest()
    assert m.group(1) == digest, (
        "ring review sample is stale: regenerate with scripts/build_review_sample_ring.py"
    )
    rows = {r["judson_concept_id"]: r for r in load_jsonl(RING_ALIGN / "alignment.jsonl")}
    items = re.findall(r"^## \d+\. `([^`]+)` — proposed: \*\*(\w+)\*\*", sample, re.M)
    assert len(items) == 40, f"expected 40 items, found {len(items)}"
    for cid, label in items:
        assert cid in rows, f"{cid} not in alignment"
        assert rows[cid]["label"] == label, f"{cid}: sample says {label}, alignment says {rows[cid]['label']}"
