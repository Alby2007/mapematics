"""Hand-authored mathlib alignment table for field-theory/linear-algebra
RESULT concepts (Brief 6 Part B). Same schema as fields_defs_table.py.

Bundled-claim discipline (Brief 5/6 rule): every claim in the Judson statement
is inventoried in coverage_fields.yaml; labels here respect the coverage
ceilings enforced by the assembler.
"""

RESULTS = {
    # ---------------- vector spaces ----------------
    "vect-proposition-1": (
        "reformulated", 0.8,
        [("zero_smul", "characterizes"), ("smul_zero", "characterizes"), ("neg_smul", "characterizes")],
        "scalar arithmetic identities in a vector space (0v = 0, a0 = 0, (-a)v = -(av)); mathlib proves these as smul_zero, zero_smul, neg_smul for any module — same content, but they are individual simp lemmas rather than a packaged proposition",
    ),
    "vect-proposition-2": (
        "exact", 0.85,
        [("Submodule.span", "characterizes")],
        "the span of a set of vectors is a subspace — mathlib's Submodule.span IS a submodule by construction (boundary node, the statement is the type of Submodule.span)",
    ),
    "vect-proposition-3": (
        "reformulated", 0.8,
        [("LinearIndependent", "characterizes")],
        "uniqueness of coefficients for independent vectors is mathlib's LinearIndependent characterization via injective repr/linear combinations — reformulated through the Finsupp machinery",
    ),
    "vect-proposition-4": (
        "reformulated", 0.75,
        [("Fintype.not_linearIndependent_iff", "characterizes")],
        "dependent iff some vector is a combination of the others — mathlib's not_linearIndependent characterizations give the nontrivial-combination form; the single-vector-as-combination form is close but not the packaged lemma",
    ),
    "spanning-independence-comparison": (
        "exact", 0.8,
        [("Basis.card_le_card_of_linearIndependent_aux", "characterizes")],
        "n spanning vectors bound the size of any independent set — mathlib's basis cardinality comparison lemmas; the exact finite form exists in the Dimension files",
    ),
    "basis-cardinality-invariance": (
        "exact", 0.85,
        [("Module.finrank", "characterizes")],
        "any two bases have the same cardinality — in mathlib this is the well-definedness of rank/finrank (mk_eq_mk_of_basis or rank_eq_card_basis); the invariance is exactly what makes finrank a function of the module only",
    ),
    "dimension-characterizations": (
        "partial", 0.75,
        [("Module.finrank", "characterizes")],
        "three bundled claims: n independent vectors form a basis, n spanning vectors form a basis, independent sets extend to bases. mathlib has linearIndependent_of_independent (first two close to basis criteria) and exists_finset_linearIndependent... for extension; the extension claim is the one most clearly present (basis extension theorems), the exact dim-n forms are scattered",
    ),

    # ---------------- extension fields ----------------
    "fundamental-theorem-of-field-theory": (
        "exact", 0.85,
        [("AdjoinRoot.instField", "characterizes"), ("AdjoinRoot.root", "characterizes")],
        "for irreducible p, AdjoinRoot p (F[x]/<p>) is a field (instField) in which AdjoinRoot.root is a zero of p — exactly Kronecker's construction; mathlib packages the extension as the quotient type directly",
        ["extension-as-algebra"],
    ),
    "transcendental-simple-extensions": (
        "none", 0.75,
        [],
        "F(alpha) ~= the rational function field F(x) for transcendental alpha — mathlib's rational function field equivalence exists in the LaurentSeries/rational-function machinery outside this extraction scope; nothing in scope carries it",
    ),
    "minimal-polynomial-existence": (
        "exact", 0.9,
        [("minpoly.monic", "characterizes"), ("minpoly.irreducible", "characterizes"), ("minpoly.dvd", "characterizes")],
        "minpoly is monic (minpoly.monic), irreducible for integral elements (minpoly.irreducible), and divides any polynomial with alpha as root (minpoly.dvd) — all three of Judson's claims are theorems about the same definition",
    ),
    "simple-extension-isomorphism": (
        "exact", 0.8,
        [("AdjoinRoot.Minpoly.toAdjoin", "characterizes")],
        "F(alpha) ~= F[x]/<p(x)> — AdjoinRoot is literally defined as the quotient by the span of the polynomial, and the equivalence to the adjoined intermediate field is the aeval/adjoin machinery (Minpoly.toAdjoin surjectivity)",
        ["extension-as-algebra"],
    ),
    "simple-extension-basis": (
        "exact", 0.85,
        [("AdjoinRoot.powerBasis", "characterizes")],
        "1, alpha, ..., alpha^(n-1) is a basis of the simple extension — exactly AdjoinRoot.powerBasis and the powerBasis machinery; uniqueness of expression is the basis property",
    ),
    "finite-extensions-algebraic": (
        "exact", 0.85,
        [("IsAlgebraic.of_finite", "characterizes")],
        "finite-dimensional extensions are algebraic — IsAlgebraic.of_finite (boundary node: finite-dimensional algebras are algebraic)",
    ),
    "tower-law": (
        "exact", 0.9,
        [("Module.finrank_mul_finrank", "defines")],
        "[K:F] = [K:E][E:F] is exactly Module.finrank_mul_finrank for the scalar tower",
    ),
    "fields-corollary-1": (
        "exact", 0.85,
        [("Module.finrank_mul_finrank", "characterizes")],
        "iterated tower law over a chain of fields — induction on Module.finrank_mul_finrank; no separate iterated form needed since the binary form composes",
    ),
    "fields-corollary-2": (
        "exact", 0.8,
        [("IntermediateField.finrank_adjoin_simple_eq_one_iff", "characterizes")],
        "deg q divides deg p for beta in F(alpha) — the divisibility form of the tower law on simple extensions; mathlib carries this via finrank divisibility in towers",
    ),
    "finite-extension-characterizations": (
        "partial", 0.75,
        [("IsAlgebraic.of_finite", "characterizes"), ("IntermediateField.adjoin.finrank", "characterizes")],
        "three-way equivalence: finite iff finitely generated by algebraics iff tower of simple algebraics. mathlib has both directions essentially (finite dimensional implies algebraic; finitely generated algebraic extensions are finite) but not as one packaged iff-chain",
    ),
    "algebraic-elements-form-field": (
        "exact", 0.8,
        [("Algebra.IsAlgebraic", "characterizes")],
        "algebraic elements over F form a subfield of E — mathlib: the algebraic closure of F in E is a subalgebra/intermediate field by the IsAlgebraic algebra machinery (boundary-class realization)",
    ),
    "fields-corollary-algebraic-numbers-field": (
        "reformulated", 0.75,
        [("Algebra.IsAlgebraic", "characterizes")],
        "algebraic numbers form a field — a specialization of the algebraic-elements theorem to Q in C; mathlib has no standalone algebraic-numbers type in scope, so this is the specialization of the general result",
    ),
    "algebraically-closed-linear-factors": (
        "exact", 0.8,
        [("IsAlgClosed.splits", "characterizes")],
        "algebraically closed iff every polynomial splits into linear factors — IsAlgClosed is defined by the splitting property of polynomials",
    ),
    "fields-corollary-4": (
        "exact", 0.8,
        [("IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic", "defines")],
        "no proper algebraic extensions of an algebraically closed field — exactly IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (the only algebraic intermediate field is the base)",
    ),
    "algebraic-closure-existence": (
        "exact", 0.8,
        [("AlgebraicClosure", "characterizes")],
        "every field has an algebraic closure — mathlib's AlgebraicClosure k is the constructed type; uniqueness up to isomorphism is part of the bundled Judson statement and is covered by the algebraic closure's universal property",
    ),
    "complex-numbers-algebraically-closed": (
        "none", 0.8,
        [],
        "the fundamental theorem of algebra (Complex.isAlgClosed) exists in mathlib but outside this extraction scope — nothing in scope carries it",
    ),
    "splitting-field-existence": (
        "exact", 0.85,
        [("Polynomial.SplittingField", "characterizes")],
        "every polynomial has a splitting field — mathlib's Polynomial.SplittingField p is the constructed type; existence is by construction",
    ),
    "field-isomorphism-extension-lemma": (
        "reformulated", 0.75,
        [("AdjoinRoot.algEquivOfEq", "characterizes")],
        "extending a field isomorphism to simple algebraic extensions root-by-root — mathlib has the adjoin-root equivalences and the algHom extension machinery; the exact one-root-at-a-time isomorphism extension is scattered across IsGalois/AdjoinRoot files rather than one lemma",
    ),
    "splitting-field-isomorphism-extension": (
        "exact", 0.8,
        [("Polynomial.IsSplittingField.adjoin_rootSet", "characterizes")],
        "isomorphisms extend to splitting fields — the splitting field uniqueness machinery in mathlib (IsSplittingField algebra equivalences)",
    ),
    "splitting-field-uniqueness": (
        "exact", 0.8,
        [("Polynomial.SplittingField.algEquivSplittingFieldAux", "characterizes")],
        "splitting fields unique up to isomorphism — mathlib's algEquiv machinery for splitting fields",
    ),
    "constructible-numbers-field": (
        "none", 0.85,
        [],
        "constructibility is not formalized in mathlib's field theory scope",
    ),
    "fields-lemma-2": (
        "none", 0.85,
        [],
        "square roots of constructible numbers are constructible — geometric constructibility not in scope",
    ),
    "fields-lemma-3": (
        "none", 0.85,
        [],
        "lines/circles over F have coefficients in F — geometric constructibility not in scope",
    ),
    "fields-lemma-lines-and-circles": (
        "none", 0.85,
        [],
        "intersections lie in quadratic extensions — geometric constructibility not in scope",
    ),
    "constructible-quadratic-towers": (
        "none", 0.85,
        [],
        "constructible iff tower of quadratic extensions — geometric constructibility not in scope",
    ),
    "fields-corollary-6": (
        "none", 0.85,
        [],
        "constructible numbers algebraic — geometric constructibility not in scope",
    ),

    # ---------------- finite fields ----------------
    "finite-field-characteristic": (
        "exact", 0.85,
        [("CharP.char_is_prime", "characterizes")],
        "a finite field has prime characteristic — CharP.char_is_prime gives primality of the characteristic for fields; finiteness forces the positive-characteristic case (boundary node)",
    ),
    "finite-field-order": (
        "exact", 0.85,
        [("FiniteField.card", "characterizes")],
        "a finite field of characteristic p has order p^n — FiniteField.card / card' exactly: cardinality equals p raised to the finrank over the prime subfield",
    ),
    "freshmans-dream": (
        "exact", 0.85,
        [("iterateFrobenius_add_apply", "characterizes")],
        "(a+b)^(p^n) = a^(p^n) + b^(p^n) in characteristic p — mathlib: the Frobenius iterate is additive because it is a ring homomorphism (iterateFrobenius_add_apply or the frobeniusAlgHom map_add)",
    ),
    "separable-derivative-test": (
        "reformulated", 0.85,
        [("Polynomial.separable_def", "characterizes")],
        "f separable iff coprime to its derivative — in mathlib this IS the definition of separable (Polynomial.separable_def: Separable f ↔ IsCoprime f (derivative f)); Judson's theorem direction is reversed, since he defines separable by distinct roots and proves the coprime criterion",
    ),
    "finite-field-existence-uniqueness": (
        "exact", 0.85,
        [("GaloisField", "characterizes"), ("FiniteField.isSplittingField_of_card_eq", "characterizes")],
        "existence and uniqueness of GF(p^n) as the splitting field of x^(p^n) - x — GaloisField constructs it; the splitting-field characterization is FiniteField.isSplittingField machinery",
    ),
    "finite-field-subfields": (
        "partial", 0.8,
        [("FiniteField.nonempty_algHom_iff_finrank_dvd", "characterizes")],
        "subfields of GF(p^n) correspond to divisors m of n — mathlib: embeddings exist iff the finrank divides (FiniteField.nonempty_algHom_iff_finrank_dvd), covering existence and the divisibility constraint; the uniqueness-as-subset claim (exactly one subfield of each order) is not a packaged mathlib lemma in scope",
    ),
    "finite-field-multiplicative-cyclic": (
        "exact", 0.9,
        [("instIsCyclicUnitsOfFinite", "defines")],
        "finite subgroups of the multiplicative group of a field are cyclic — instIsCyclicUnitsOfFinite is exactly this as an instance",
    ),
    "finite-field-units-cyclic": (
        "exact", 0.85,
        [("instIsCyclicUnitsOfFinite", "characterizes")],
        "the multiplicative group of a finite field is cyclic — the same instance instantiated at the full unit group",
    ),
    "finite-extensions-simple": (
        "exact", 0.8,
        [("Field.exists_primitive_element_of_finite_bot", "characterizes")],
        "finite extensions of finite fields are simple — special case of the primitive element theorem (finite fields are perfect); mathlib's primitive element machinery covers it",
    ),
    "cyclic-codes-are-ideals": (
        "none", 0.9,
        [],
        "cyclic codes as ideals — coding theory outside mathlib scope",
    ),
    "finite-proposition-3": (
        "none", 0.9,
        [],
        "generator and parity matrices for cyclic codes — coding theory outside mathlib scope",
    ),
    "vandermonde-determinant-formula": (
        "none", 0.8,
        [],
        "the Vandermonde determinant exists in mathlib's matrix theory but outside the bounded extraction scope",
    ),
    "bch-bound": (
        "none", 0.9,
        [],
        "the BCH minimum-distance bound — coding theory outside mathlib scope",
    ),
    "finite-theorem-6": (
        "none", 0.9,
        [],
        "BCH code equivalences — coding theory outside mathlib scope",
    ),

    # ---------------- galois theory ----------------
    "field-automorphisms-form-group": (
        "exact", 0.85,
        [("RingAut.instGroup", "characterizes")],
        "the automorphisms of a field form a group under composition — mathlib: ring automorphisms have a group instance RingAut.instGroup; the Galois-group-as-subgroup refinement is the fixingSubgroup machinery",
    ),
    "fixing-automorphisms-form-group": (
        "exact", 0.85,
        [("IntermediateField.fixingSubgroup", "characterizes")],
        "the F-fixing automorphisms form a group — mathlib packages exactly this as IntermediateField.fixingSubgroup, a subgroup of the automorphism group",
    ),
    "galois-group-permutes-roots": (
        "exact", 0.85,
        [("Polynomial.Gal.galAction", "defines")],
        "elements of the Galois group permute the roots of a polynomial over the base — exactly mathlib's Polynomial.Gal.galAction, the action of the Galois group on the root set",
    ),
    "galois-proposition-4": (
        "reformulated", 0.75,
        [("AdjoinRoot.algEquivOfEq", "characterizes")],
        "conjugate elements give isomorphic simple extensions — mathlib realizes this through the adjoin-root equivalences for roots of the same minimal polynomial; the conjugation-isomorphism as a packaged statement is scattered",
    ),
    "galois-group-order-equals-degree": (
        "exact", 0.9,
        [("IsGalois.card_aut_eq_finrank", "defines")],
        "|G(E/F)| = [E:F] for Galois extensions — exactly IsGalois.card_aut_eq_finrank",
    ),
    "finite-field-galois-group-cyclic": (
        "exact", 0.8,
        [("FiniteField.instIsCyclicAlgEquivOfFinite", "characterizes")],
        "the Galois group of a finite-field extension is cyclic (generated by Frobenius) — mathlib's cyclic-automorphism instance for finite fields",
    ),
    "irreducible-separable-criteria": (
        "partial", 0.8,
        [("Irreducible.separable", "characterizes")],
        "two bundled claims: irreducibles are separable in characteristic zero (Irreducible.separable covers the perfect-field cases including char 0), and in char p unless a polynomial in x^p — the second refined criterion is not a single mathlib lemma",
    ),
    "primitive-element-theorem": (
        "exact", 0.9,
        [("Field.exists_primitive_element", "defines")],
        "finite separable extensions are simple — exactly Field.exists_primitive_element",
    ),
    "fixed-set-is-subfield": (
        "exact", 0.85,
        [("IntermediateField.fixedField", "characterizes")],
        "the fixed set of automorphisms is a subfield — mathlib's fixedField IS an intermediate field by construction",
    ),
    "galois-corollary-2": (
        "exact", 0.85,
        [("IntermediateField.fixedField", "characterizes")],
        "the fixed field of a subgroup of aut(F) — same realization, instantiated at subgroup",
    ),
    "fixed-field-of-galois-group": (
        "exact", 0.9,
        [("IsGalois.fixedField_fixingSubgroup", "defines")],
        "the fixed field of G(E/F) is exactly F for Galois extensions — IsGalois.fixedField_fixingSubgroup / InfiniteGalois.fixedField_fixingSubgroup",
    ),
    "degree-bounded-by-group-order": (
        "exact", 0.8,
        [("IsGalois.card_fixingSubgroup_eq_finrank", "characterizes")],
        "[E:F] <= |G| for the fixed field of a finite group — mathlib's linear independence of characters machinery gives the degree/group-order relations",
    ),
    "galois-extension-characterizations": (
        "exact", 0.85,
        [("IsGalois", "characterizes"), ("isGalois_iff", "characterizes")],
        "finite normal separable iff splitting field of separable polynomial iff fixed field of finite group — mathlib's IsGalois is normal+separable by definition and the iff-characterizations exist (isGalois_iff family)",
    ),
    "galois-corollary-3": (
        "exact", 0.8,
        [("IsGalois.fixedField_eq_iff_fixingSubgroup_eq", "characterizes")],
        "a finite group with F = K_G is the full Galois group — the order-squeeze follows from the correspondence equalities",
    ),
    "fundamental-theorem-of-galois-theory": (
        "exact", 0.85,
        [("IntermediateField.fixingSubgroup_fixedField", "characterizes"), ("IsGalois.fixedField_fixingSubgroup", "characterizes"), ("InfiniteGalois.normal_iff_isGalois", "characterizes")],
        "THE correspondence: subfields biject with subgroups (fixingSubgroup_fixedField / fixedField_fixingSubgroup are the two inverse directions), order-reversing (the Galois insertion), degrees match indices, normality corresponds (InfiniteGalois.normal_iff_isGalois). mathlib has all pieces; no single packaged 'fundamental theorem' declaration",
    ),
    "radical-extension-solvable-group": (
        "none", 0.85,
        [],
        "Galois groups of x^n - a solvable — radical solvability theory not in mathlib scope",
    ),
    "normal-radical-closure": (
        "none", 0.85,
        [],
        "normal radical closures — radical extension theory not in mathlib scope",
    ),
    "solvable-by-radicals-solvable-group": (
        "none", 0.85,
        [],
        "solvable by radicals implies solvable Galois group — the forward direction of the solvability theory is not in mathlib scope",
    ),
    "transposition-and-p-cycle-generate": (
        "none", 0.75,
        [],
        "a transposition and a p-cycle generate S_p — combinatorial group generation fact; may exist in mathlib's permutation group theory but outside this extraction scope",
    ),
    "fundamental-theorem-of-algebra": (
        "none", 0.8,
        [],
        "FTA exists in mathlib (Complex.isAlgClosed) but outside this extraction scope — nothing in scope carries it",
    ),
}
