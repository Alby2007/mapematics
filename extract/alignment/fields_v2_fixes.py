"""Brief 7 A2: row-level corrections for the fields alignment v2.

The 12 wrong items from review/alignment_sample_fields.claude.md are the
development set, fixed at the rule level:
- false absences in linear algebra: boundary nodes realized per the Ernst v2
  boundary convention (LinearMap, DirectSum, Module.Basis.dualBasis, Module.Dual)
- relative vs absolute algebraic closure: algebraicClosure F E is the relative
  object; AlgebraicClosure F is the absolute construction
- bare definitions replaced by the lemmas that actually state the claims
- coverage notes corrected so they do not narrow the source claim
- finite-field-galois-group-cyclic downgraded per the coverage ceiling rule

Format matches the v1 tables: concept -> (label, confidence, realizations,
justification). Rows here REPLACE the v1 rows entirely in the v2 assembly.
"""

FIXES = {
    # --- dev set item 1: relative vs absolute algebraic closure ---
    "algebraic-closure": (
        "exact", 0.85,
        [("algebraicClosure", "defines"), ("IsAlgClosed", "defines")],
        "Judson defines two things in one block: the algebraic closure of F *in E* "
        "(the elements of E algebraic over F) and the notion of an algebraically closed "
        "field. mathlib's algebraicClosure F E : IntermediateField F E is exactly the "
        "relative object (NOT AlgebraicClosure k, which is the absolute construction), "
        "and IsAlgClosed is the algebraically-closed predicate.",
    ),
    # --- dev set item 2: uniqueness is IsAlgClosure.equiv, not the construction ---
    "algebraic-closure-existence": (
        "exact", 0.8,
        [("AlgebraicClosure", "characterizes"), ("IsAlgClosure.equiv", "characterizes")],
        "existence is the AlgebraicClosure construction itself (every field has its "
        "closure as a type, with AlgebraicClosure.isAlgClosed making it algebraically "
        "closed); uniqueness up to isomorphism is IsAlgClosure.equiv — two algebraic "
        "closures of the same base are isomorphic. The v1 row claimed uniqueness was "
        "part of the construction, which states no such thing.",
    ),
    # --- dev set item 3: IsAlgebraic is exactly 'root of a nonzero polynomial' ---
    "algebraic-element": (
        "exact", 0.85,
        [("IsAlgebraic", "defines")],
        "alpha algebraic over F — a zero of a nonzero polynomial over F — is exactly "
        "mathlib's IsAlgebraic F alpha (exists p nonzero with aeval alpha p = 0); "
        "boundary node in Mathlib/RingTheory/Algebraic/Defs.lean, validated per the "
        "Ernst v2 boundary convention. The v1 realization IsIntegral requires a MONIC "
        "polynomial, which coincides with algebraic only over a field — reformulated "
        "at best, and IsAlgebraic is the exact predicate.",
    ),
    # --- dev set item 4: the subfield of algebraic elements IS algebraicClosure ---
    "algebraic-elements-form-field": (
        "reformulated", 0.8,
        [("algebraicClosure", "characterizes")],
        "the set of elements of E algebraic over F forms a subfield — mathlib packages "
        "this as the algebraicClosure F E intermediate field itself: the closure under "
        "the field operations is the structure, not a separately stated theorem. "
        "Reformulated because the theorem content is definitional in mathlib. "
        "Algebra.IsAlgebraic (the v1 realization) is the predicate that a whole "
        "extension is algebraic — a different statement.",
    ),
    # --- dev set item 5: wrong lemma -> FixedPoints.finrank_le_card ---
    "degree-bounded-by-group-order": (
        "exact", 0.8,
        [("FixedPoints.finrank_le_card", "characterizes")],
        "[E:F] <= |G| for F the fixed field of a finite group of automorphisms — "
        "exactly FixedPoints.finrank_le_card: finrank of F over FixedPoints.subfield "
        "is at most the cardinality of G (Artin's lemma). The v1 realization "
        "IsGalois.card_fixingSubgroup_eq_finrank is a Galois-case EQUALITY, a "
        "different and stronger statement.",
    ),
    # --- dev set item 6: order claim unrealized -> coverage ceiling forces partial ---
    "finite-field-galois-group-cyclic": (
        "partial", 0.8,
        [("FiniteField.instIsCyclicAlgEquivOfFinite", "characterizes")],
        "the Galois group of a finite-field extension is cyclic — mathlib's cyclic "
        "automorphism instance covers the cyclicity claim; the order-k claim "
        "([E:F] = k implies |G(E/F)| = k) is the degree-automorphism equality in "
        "the Galois case and is not separately realized, so the coverage ceiling "
        "caps the label at partial (v1 violated this rule).",
    ),
    # --- dev set item 7: nonconstant p, not irreducible p ---
    "fundamental-theorem-of-field-theory": (
        "exact", 0.8,
        [("AlgebraicClosure", "characterizes"), ("AlgebraicClosure.isAlgClosed", "characterizes"),
         ("IsAlgClosed.exists_root", "characterizes")],
        "Kronecker's theorem for ANY nonconstant polynomial: take the algebraic "
        "closure of F (a field extension via the algebra structure, per the "
        "fields conventions block); it is algebraically closed "
        "(AlgebraicClosure.isAlgClosed), and IsAlgClosed.exists_root gives a root "
        "of any positive-degree polynomial in it. The v1 row realized only the "
        "irreducible case through AdjoinRoot, narrowing the source claim.",
    ),
    # --- dev set item 8: the general lemma, not the coordinate auxiliary ---
    "spanning-independence-comparison": (
        "exact", 0.8,
        [("linearIndependent_le_span", "characterizes")],
        "n spanning vectors bound the size of any independent set — exactly "
        "linearIndependent_le_span: a linearly independent family bounded by the "
        "cardinality of a spanning set. The v1 realization "
        "Basis.card_le_card_of_linearIndependent_aux is an auxiliary lemma about "
        "coordinate vectors, not the general statement.",
    ),
    # --- dev set item 9: claims need lemmas, not the bare finrank definition ---
    "dimension-characterizations": (
        "partial", 0.75,
        [("basisOfLinearIndependentOfCardEqFinrank", "characterizes"),
         ("basisOfTopLeSpanOfCardEqFinrank", "characterizes")],
        "three bundled claims: n independent vectors form a basis "
        "(basisOfLinearIndependentOfCardEqFinrank), n spanning vectors form a basis "
        "(basisOfTopLeSpanOfCardEqFinrank), independent sets extend to bases "
        "(linearIndependent_le_basis — not realized as a row realization because the "
        "first two already fix the label; recorded in coverage). The v1 row mapped "
        "claims to the bare definition Module.finrank, which states none of them.",
    ),
    # --- dev set item 10: the isomorphism extension machinery ---
    "field-isomorphism-extension-lemma": (
        "reformulated", 0.75,
        [("minpoly.algEquiv", "characterizes"),
         ("IntermediateField.algHomAdjoinIntegralEquiv", "characterizes")],
        "extending a field isomorphism to simple algebraic extensions root-by-root: "
        "minpoly.algEquiv gives the canonical isomorphism of simple extensions by "
        "roots of the same minimal polynomial, and "
        "IntermediateField.algHomAdjoinIntegralEquiv is the extension-of-homs "
        "equivalence. Reformulated: mathlib works within one base field or along "
        "algebra homomorphisms rather than along an arbitrary isomorphism of "
        "distinct fields. The v1 realization AdjoinRoot.algEquivOfEq is an "
        "equivalence for EQUAL polynomials, not the extension lemma.",
    ),
    # --- dev set item 11: same object as item 4 ---
    "fields-corollary-algebraic-numbers-field": (
        "reformulated", 0.75,
        [("algebraicClosure", "characterizes")],
        "the algebraic numbers form a field — the special case of "
        "algebraic-elements-form-field for Q in C, realized by the same object: "
        "algebraicClosure of the rationals inside the complex numbers IS the field "
        "of algebraic numbers. Reformulated as in the parent theorem.",
    ),
    # --- dev set item 12: Transcendental exists (false absence) ---
    "transcendental-element": (
        "exact", 0.85,
        [("Transcendental", "defines")],
        "transcendental over F means not algebraic over F — mathlib's Transcendental "
        "R x is exactly that predicate (boundary node in "
        "Mathlib/RingTheory/Algebraic/Defs.lean, validated per the Ernst v2 boundary "
        "convention). The v1 row claimed no transcendence predicate exists in the "
        "data — false, it is a boundary node.",
    ),
    # --- linear algebra false absences (boundary nodes exist) ---
    "direct-sum-vector-spaces": (
        "more_general", 0.75,
        [("DirectSum", "defines")],
        "the direct sum of vector spaces — mathlib's DirectSum is the direct sum of "
        "an indexed family of modules over a ring (boundary node in "
        "Mathlib/Algebra/DirectSum/Basic.lean, validated per the Ernst v2 boundary "
        "convention). more_general: modules over rings, indexed families rather "
        "than two vector spaces; the v1 'outside the bounded slice' absence claim "
        "was false — the boundary rule applies.",
    ),
    "dual-basis": (
        "exact", 0.8,
        [("Module.Basis.dualBasis", "defines")],
        "the dual basis of an ordered basis — exactly Module.Basis.dualBasis "
        "(boundary node, validated per the Ernst v2 boundary convention). The v1 "
        "absence claim was false.",
    ),
    "dual-space": (
        "exact", 0.8,
        [("Module.Dual", "defines")],
        "the dual space V* = Hom(V, F) — exactly Module.Dual R M, the module of "
        "linear maps to the base ring (boundary node in Mathlib/LinearAlgebra/Dual/"
        "Defs.lean, validated per the Ernst v2 boundary convention). The v1 absence "
        "claim was false — the node exists as a boundary node.",
    ),

    # --- radical-solvability false absences (found by the rule-level evidence
    # requirement, beyond the review's dev set) ---
    "solvable-by-radicals": (
        "reformulated", 0.75,
        [("solvableByRad", "characterizes")],
        "solvable by radicals — mathlib's solvableByRad F E is the intermediate field "
        "of radical-expressible elements, in scope in Mathlib/FieldTheory. Reformulated: "
        "Judson defines the chain property of an extension (F_i = F_{i-1}(alpha_i) with "
        "alpha_i^n in F_{i-1}); mathlib packages the maximal radical subextension as a "
        "structure. The v1 absence claim was false.",
    ),
    "extension-by-radicals": (
        "reformulated", 0.75,
        [("solvableByRad", "characterizes")],
        "extension by radicals — same mathlib object as solvable-by-radicals "
        "(solvableByRad F E); the two Judson concepts share a defining text block and "
        "both map to the radical-closure intermediate field. Reformulated as there.",
    ),
    "radical-extension-solvable-group": (
        "exact", 0.8,
        [("gal_X_pow_sub_C_isSolvable", "characterizes")],
        "the Galois group of x^n - a is solvable — exactly gal_X_pow_sub_C_isSolvable "
        "(in scope in Mathlib/FieldTheory). mathlib states it without the "
        "characteristic-zero hypothesis; the Galois group of the polynomial is the "
        "automorphism group of its splitting field, matching G(E/F). The v1 absence "
        "claim was false.",
    ),
    "solvable-by-radicals-solvable-group": (
        "reformulated", 0.75,
        [("isSolvable_gal_minpoly", "characterizes")],
        "solvable by radicals implies solvable Galois group — mathlib's "
        "isSolvable_gal_minpoly: any element of solvableByRad has a minimal "
        "polynomial whose Galois group is solvable. Reformulated: mathlib quantifies "
        "over elements of the radical closure and their minimal polynomials rather "
        "than over polynomials whose roots are radical-expressible, and drops the "
        "characteristic-zero hypothesis. The v1 absence claim was false.",
    ),

    # --- stale wording: the realization is in-scope ring_theory, not outside anything ---
    "root-multiplicity": (
        "reformulated", 0.8,
        [("Polynomial.rootMultiplicity", "defines")],
        "the multiplicity of a as a root of p — Polynomial.rootMultiplicity a p is the "
        "same notion (greatest power of X - C a dividing p), in scope in the polynomial "
        "roots files. Reformulated only because mathlib defines it for rings generally, "
        "with the field case a specialization.",
    ),
}
