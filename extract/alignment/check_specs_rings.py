"""Hand-authored Lean 4 statements for ring-theory Judson result concepts (Brief 4).

Same format as check_specs.py: SPECS concept_id -> statement parts for exact?,
WITNESSES for construction-valued goals, NOT_FORMALISED with reasons.

Faithfulness rules identical to group theory: every hypothesis with its role,
no strengthening, mathlib-canonical shapes.
"""

SPECS: dict[str, list[str]] = {
    # every finite integral domain is a field
    "finite-domain-is-field": [
        "  (D : Type*) [CommRing D] [IsDomain D] [Finite D] :\n"
        "    IsField D",
    ],

    # maximal ideal iff quotient is a field
    "maximal-ideal-iff-field": [
        "  (R : Type*) [CommRing R] (M : Ideal R) :\n"
        "    M.IsMaximal ↔ IsField (R ⧸ M)",
    ],

    # prime ideal iff quotient is a domain
    "prime-ideal-iff-domain": [
        "  (R : Type*) [CommRing R] (P : Ideal R) :\n"
        "    IsDomain (R ⧸ P) ↔ P.IsPrime",
    ],

    # every maximal ideal is prime
    "maximal-ideal-is-prime": [
        "  (R : Type*) [CommRing R] {M : Ideal R} (h : M.IsMaximal) :\n"
        "    M.IsPrime",
    ],

    # degree of product is sum of degrees in a domain
    "polynomial-degree-additive": [
        "  (R : Type*) [CommRing R] [IsDomain R] (p q : Polynomial R) :\n"
        "    (p * q).degree = p.degree + q.degree",
    ],

    # at most n zeros for degree n (domain form is the honest mathlib shape)
    "zeros-bounded-by-degree": [
        "  (R : Type*) [CommRing R] [IsDomain R] {p : Polynomial R} (hp : p ≠ 0) :\n"
        "    p.roots.card ≤ p.natDegree",
    ],

    # factor theorem: x - a divides p iff p(a) = 0 — via the remainder identity
    # factor theorem moved to exact witnesses: Polynomial.dvd_iff_isRoot states it
    # verbatim (X - C a divides p iff a is a root) — the IsRoot definitional unfolding

    # eisenstein's criterion
    "eisenstein-criterion": [
        "  (R : Type*) [CommRing R] [IsDomain R] {f : Polynomial R} {P : Ideal R}\n"
        "    (hP : P.IsPrime) (hlead : f.leadingCoeff ∉ P)\n"
        "    (hmem : ∀ n : ℕ, (n : WithBot ℕ) < f.degree → f.coeff n ∈ P)\n"
        "    (hdeg : 0 < f.degree) (hsq : f.coeff 0 ∉ P ^ 2) (hprim : f.IsPrimitive) :\n"
        "    Irreducible f",
    ],

    # gauss's lemma: product of primitives is primitive
    "gauss-lemma-primitive": [
        "  (R : Type*) [CommRing R] [NormalizedGCDMonoid R] {p q : Polynomial R}\n"
        "    (hp : p.IsPrimitive) (hq : q.IsPrimitive) :\n"
        "    (p * q).IsPrimitive",
    ],

    # content is multiplicative
    "content-multiplicative": [
        "  (R : Type*) [CommRing R] [StrongNormalizedGCDMonoid R] {p q : Polynomial R} :\n"
        "    (p * q).content = p.content * q.content",
    ],

    # irreducibility transfer for primitive polynomials
    "irreducible-transfer-lemma": [
        "  (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]\n"
        "    {p : Polynomial R} (hp : p.IsPrimitive) :\n"
        "    Irreducible p ↔ Irreducible (p.map (algebraMap R (FractionRing R)))",
    ],

    # divisibility reversed by ideal inclusion (the dvd half)
    "divisibility-ideal-inclusion": [
        "  (R : Type*) [CommRing R] {a b : R} :\n"
        "    Ideal.span {a} ∣ Ideal.span {b} ↔ a ∣ b",
    ],

    # irreducible iff maximal span in a PID (forward half)
    "pid-maximal-iff-irreducible": [
        "  (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {p : R} (hp : Irreducible p) :\n"
        "    (Ideal.span {p}).IsMaximal",
    ],

    # kernel of a ring homomorphism is an ideal — propositional content: kernel
    # membership is closed under absorption
    "ring-kernel-is-ideal": [
        "  {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R) {x : R} (hx : x ∈ RingHom.ker f) :\n"
        "    r * x ∈ RingHom.ker f",
    ],

    # evaluation is a homomorphism — propositional kernel form
    "evaluation-is-homomorphism": [
        "  (R : Type*) [CommRing R] (a : R) (p q : Polynomial R) :\n"
        "    (Polynomial.evalRingHom a) (p * q) = (Polynomial.evalRingHom a) p * (Polynomial.evalRingHom a) q",
    ],

    # cancellation in a domain
    "cancellation-iff-domain": [
        "  (D : Type*) [CommRing D] [IsDomain D] {a b c : D} (ha : a ≠ 0) (h : a * b = a * c) :\n"
        "    b = c",
    ],

    # rational roots theorem: numerator divides constant, denominator leading coeff

    # characteristic order lemma: additive order of 1 is the characteristic
}

# construction/instance-valued goals: verified by witness files (like Brief 3)
# values: (kind, payload). kind 'decl' -> #check @decl; 'exact' -> theorem-body witness;
# 'instance' -> inferInstance goal on the given type.
# values: (kind, payload, ...). kinds:
#   'decl'     -> #check @payload (existence in the pinned environment)
#   'instance' -> example : payload := inferInstance (typeclass chain resolution)
#   'exact'    -> theorem with the given body closed by `exact payload`
WITNESSES: dict[str, tuple] = {
    "ring-first-isomorphism-theorem": (
        "exact",
        "⟨RingHom.quotientKerEquivOfSurjective hf⟩",
        "  {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f) :\n"
        "    Nonempty (R ⧸ RingHom.ker f ≃+* S)",
    ),
    "chinese-remainder-theorem": (
        "exact",
        "⟨Ideal.quotientInfRingEquivPiQuotient f hf⟩",
        "  (R : Type*) [CommRing R] {ι : Type*} [Finite ι] (f : ι → Ideal R)\n"
        "    (hf : Pairwise (Function.onFun IsCoprime f)) :\n"
        "    Nonempty (R ⧸ ⨅ i, f i ≃+* ((i : ι) → R ⧸ f i))",
    ),
    "integers-ideals-principal": ("instance", "", "IsPrincipalIdealRing ℤ"),
    "euclidean-is-pid": ("instance", "(R : Type*) [EuclideanDomain R]", "IsPrincipalIdealRing R"),
    "pid-is-ufd": ("instance", "(R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]", "UniqueFactorizationMonoid R"),
    "pid-satisfies-acc": ("instance", "(R : Type*) [Semiring R] [IsPrincipalIdealRing R]", "IsNoetherianRing R"),
    "ufd-polynomial-is-ufd": ("instance", "(D : Type*) [CommRing D] [UniqueFactorizationMonoid D]", "UniqueFactorizationMonoid (Polynomial D)"),
    "integer-polynomial-is-ufd": ("instance", "", "UniqueFactorizationMonoid (Polynomial ℤ)"),
    "field-polynomial-is-ufd": ("instance", "(K : Type*) [Field K]", "UniqueFactorizationMonoid (Polynomial K)"),
    "field-polynomial-ufd-again": ("instance", "(K : Type*) [Field K]", "UniqueFactorizationMonoid (Polynomial K)"),
    "multivariate-polynomial-is-ufd": ("decl", "MvPolynomial.uniqueFactorizationMonoid"),
    "polynomial-ring-pid": ("instance", "(K : Type*) [Field K]", "IsPrincipalIdealRing (Polynomial K)"),
    "polynomial-division-algorithm": ("instance", "(K : Type*) [Field K]", "EuclideanDomain (Polynomial K)"),
    "characteristic-order-lemma": ("exact", "CharP.addOrderOf_one R",
        "  (R : Type*) [NonAssocRing R] :\n"
        "    CharP R (addOrderOf (1 : R))"),
    "rational-roots-theorem": ("exact", "num_dvd_of_is_root h",
        "  {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field K]\n"
        "    [Algebra A K] [IsFractionRing A K] {p : Polynomial A} {r : K}\n"
        "    (h : (Polynomial.aeval r) p = 0) :\n"
        "    IsFractionRing.num A r ∣ p.coeff 0"),
    "factor-theorem": ("exact", "Polynomial.dvd_iff_isRoot",
        "  {R : Type*} [CommRing R] {p : Polynomial R} {a : R} :\n"
        "    Polynomial.X - Polynomial.C a ∣ p ↔ p.IsRoot a"),
}

NOT_FORMALISED: dict[str, str] = {
    "ring-arithmetic-identities": "trivial typeclass lemmas, not a single formalisable statement",
    "subring-criterion": "definitional in mathlib, nothing to prove",
    "ring-homomorphism-properties": "instance-level facts spread across the hierarchy",
    "quotient-ring-exists": "the construction itself, not a proposition",
    "ring-canonical-homomorphism": "surjectivity of the mk map is construction-level",
    "ring-second-isomorphism-theorem": "no mathlib statement to check against; formalisation would be a new proof",
    "ring-third-isomorphism-theorem": "no mathlib statement to check against",
    "ring-correspondence-theorem": "no mathlib statement to check against",
    "chinese-remainder-lemma": "subsumed by the theorem-level CRT check",
    "polynomial-ring-is-ring": "the instance itself, not a proposition",
    "polynomial-division-algorithm": "construction-valued (quotient and remainder exist)",
    "zeros-bounded-by-degree-extra": "duplicate",
    "polynomial-gcd-linear-combination": "no in-scope mathlib statement",
    "rational-polynomial-integer-form": "no direct mathlib statement shape",
    "gauss-lemma-monic": "subsumed by irreducible-transfer-lemma",
    "maximal-ideal-iff-irreducible": "general-ring version overlaps pid-maximal-iff-irreducible",
    "fractions-equivalence-relation": "construction detail, not a Judson-level theorem",
    "fractions-operations-well-defined": "construction detail",
    "field-of-fractions-is-field": "the instance itself",
    "field-of-fractions-exists": "the construction itself",
    "char-zero-contains-rationals": "field theory outside scope",
    "char-p-contains-zp": "field theory outside scope",
    "pid-irreducible-is-prime": "deep instance chain, not a single exact? goal",
    "euclidean-is-ufd": "transitive instance chain, not a single goal",
    "monic-factorization-descent": "subsumed by irreducible-transfer-lemma",
    "domain-characteristic-prime": "no in-scope mathlib statement",
}
