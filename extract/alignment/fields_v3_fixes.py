"""Brief 8 A2 — fields alignment v3 fixes.

Development set: the 6 wrong items from review/alignment_sample_fields_v2.md
(independent review, precision 34/40 = 0.85). Each correction is the exact
declaration the reviewer named, verified present in the pinned extraction
scope (data/mathlib_fields1/nodes.full.jsonl). Roles follow the schema
vocabulary: defines / characterizes / twin / mention.

Never edits v2 outputs: these fixes apply only in assemble_fields_v3.py.
"""

# same tuple shape as fields_v2_fixes.FIXES:
# (label, confidence, [(node_id, role)], justification)
FIXES_V3 = {
    # reviewer: realized by the bare Module.finrank definition, but
    # mk_eq_mk_of_basis (in the data) states exactly that any two bases have
    # the same cardinality. Rule-level cause: the retrieval preferred the
    # definition node over the invariance lemma. Fix: realize on the lemma,
    # keep the definition as the defining realization.
    "basis-cardinality-invariance": (
        "exact", 0.85,
        [("mk_eq_mk_of_basis", "characterizes"), ("Module.finrank", "defines")],
        "any two bases of a vector space have the same cardinality — mathlib: "
        "mk_eq_mk_of_basis (StrongRankCondition) is exactly the invariance "
        "statement; Module.finrank is the well-defined dimension it feeds "
        "(Brief 8 A2: was realized on the bare definition alone)",
    ),

    # reviewer: finrank_adjoin_simple_eq_one_iff is about degree 1, wrong lemma;
    # minpoly.degree_dvd is exactly 'deg of the minimal polynomial divides the
    # degree of the extension'.
    "fields-corollary-2": (
        "exact", 0.8,
        [("minpoly.degree_dvd", "characterizes")],
        "for beta in F(alpha), deg(minpoly beta) divides deg(minpoly alpha) — "
        "mathlib: minpoly.degree_dvd states exactly the divisibility "
        "(Brief 8 A2: replaces the degree-1 iff, which was the wrong lemma)",
    ),

    # reviewer: the 'frobenius has order n' claim had no realization although
    # FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic is in the data.
    "frobenius-map": (
        "exact", 0.85,
        [("FiniteField.frobeniusAlgEquivOfAlgebraic", "defines"),
         ("FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic", "characterizes")],
        "the Frobenius map of a finite field extension is an automorphism of "
        "order n — mathlib: frobeniusAlgEquivOfAlgebraic defines the "
        "automorphism and orderOf_frobeniusAlgEquivOfAlgebraic states its "
        "order equals the degree (Brief 8 A2: the order realization was "
        "missing)",
    ),

    # reviewer: fixedField_eq_iff_fixingSubgroup_eq assumes E/F already Galois;
    # Judson's corollary is Artin's theorem — G is the full automorphism group
    # when F = K_G. FixedPoints.toAlgAutMulEquiv is the correct realization.
    "galois-corollary-3": (
        "exact", 0.8,
        [("FixedPoints.toAlgAutMulEquiv", "characterizes")],
        "if F = K_G for a finite group G of automorphisms of K, then G is the "
        "full Galois group — mathlib: FixedPoints.toAlgAutMulEquiv gives the "
        "canonical equivalence G ≃* (K ≃ₐ[F] K) exactly when F is the fixed "
        "field (Brief 8 A2: replaces the already-Galois iff, which begged the "
        "question)",
    ),

    # reviewer: label exact but lean verified_partial, and the splitting-field
    # claim was mapped to isGalois_iff which doesn't state it; IsGalois.tfae
    # is the correct carrier.
    "galois-extension-characterizations": (
        "exact", 0.85,
        [("IsGalois.tfae", "characterizes"), ("IsGalois", "defines")],
        "finite extension equivalences: Galois iff normal+separable iff "
        "splitting field of a separable polynomial iff fixed-field and order "
        "conditions — mathlib: IsGalois.tfae is exactly the equivalence list "
        "(Brief 8 A2: replaces isGalois_iff, which states only one direction "
        "of one equivalence)",
    ),

    # reviewer: AdjoinRoot.Minpoly.toAdjoin is a surjective map, not the
    # isomorphism; minpoly.equivAdjoin is F[x]/<p> ≃ₐ F(alpha).
    "simple-extension-isomorphism": (
        "exact", 0.8,
        [("minpoly.equivAdjoin", "characterizes")],
        "F(alpha) ≅ F[x]/(p(x)) for alpha algebraic with minimal polynomial p "
        "— mathlib: minpoly.equivAdjoin is the algebra isomorphism AdjoinRoot "
        "(minpoly R x) ≃ₐ R[x] (the hypotheses hold automatically for fields: "
        "a field is an integrally closed domain and its modules are "
        "torsion-free) (Brief 8 A2: replaces the bare surjection)",
    ),
}
