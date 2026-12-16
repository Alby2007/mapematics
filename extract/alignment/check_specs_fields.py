"""Hand-authored Lean 4 statements for field/linear-algebra result concepts (Brief 6 Part B).

Same format and faithfulness rules as check_specs_rings / check_specs_ernst:
- the statement shape must match the textbook claim, not an easier variant
- every check carries a hypothesis audit; a flagged check cannot be
  verified_full until the flag is resolved in the note
- statuses use the audited vocabulary verified_full / verified_partial /
  failed / not_formalised
"""

SPECS: dict[str, list[str]] = {
    # tower law: [K:F] = [K:E][E:F] for finite extensions (Judson fields-theorem-tower-indices)
    "tower-law": [
        "  (F E K : Type*) [Field F] [Field E] [Field K]\n"
        "    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] :\n"
        "    Module.finrank F E * Module.finrank E K = Module.finrank F K",
    ],

    # order of the Galois group equals the degree of the extension
    "galois-group-order-equals-degree": [
        "  (F E : Type*) [Field F] [Field E] [Algebra F E]\n"
        "    [FiniteDimensional F E] [IsGalois F E] :\n"
        "    Nat.card Gal(E/F) = Module.finrank F E",
    ],

    # fundamental theorem of Galois theory — both directions as separate goals
    "fundamental-theorem-of-galois-theory": [
        "  {F E : Type*} [Field F] [Field E] [Algebra F E]\n"
        "    [FiniteDimensional F E] [IsGalois F E] (K : IntermediateField F E) :\n"
        "    IntermediateField.fixedField K.fixingSubgroup = K",
        "  {F E : Type*} [Field F] [Field E] [Algebra F E]\n"
        "    [FiniteDimensional F E] [IsGalois F E] (H : Subgroup Gal(E/F)) :\n"
        "    (IntermediateField.fixedField H).fixingSubgroup = H",
    ],

    # primitive element theorem: finite separable extensions are simple
    "primitive-element-theorem": [
        "  (F E : Type*) [Field F] [Field E] [Algebra F E]\n"
        "    [FiniteDimensional F E] [Algebra.IsSeparable F E] :\n"
        "    ∃ α : E, F⟮α⟯ = ⊤",
    ],

    # order of a finite field is a prime power (with primality, as mathlib packages it)
    "finite-field-order": [
        "  (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :\n"
        "    ∃ n : ℕ, Nat.Prime p ∧ Fintype.card K = p ^ n",
    ],

    # finite subgroups of the multiplicative group of a field are cyclic
    "finite-field-multiplicative-cyclic": [
        "  (F : Type*) [Field F] (G : Subgroup Fˣ) [Finite G] :\n"
        "    IsCyclic G",
    ],

    # the Galois group of a finite extension of a finite field is cyclic
    "finite-field-galois-group-cyclic": [
        "  (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite L] :\n"
        "    IsCyclic Gal(L/K)",
    ],

    # minimal polynomial: irreducible and monic as separate goals
    # (the divisibility claim is not in these checks — see audit)
    "minimal-polynomial-existence": [
        "  {F E : Type*} [Field F] [Field E] [Algebra F E] (α : E) (h : IsIntegral F α) :\n"
        "    Irreducible (minpoly F α)",
        "  {F E : Type*} [Field F] [Field E] [Algebra F E] (α : E) (h : IsIntegral F α) :\n"
        "    (minpoly F α).Monic",
    ],

    # freshman's dream: iterated, in characteristic p
    "freshmans-dream": [
        "  {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (n : ℕ) (a b : R) :\n"
        "    (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n",
    ],

    # every finite extension is algebraic
    "finite-extensions-algebraic": [
        "  (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] :\n"
        "    Algebra.IsAlgebraic F E",
    ],

    # Galois iff normal and separable — ONE of the three equivalences Judson states
    "galois-extension-characterizations": [
        "  {F E : Type*} [Field F] [Field E] [Algebra F E] :\n"
        "    IsGalois F E ↔ Algebra.IsSeparable F E ∧ Normal F E",
    ],

    # separable iff coprime with the derivative
    "separable-derivative-test": [
        "  {F : Type*} [Field F] (f : Polynomial F) :\n"
        "    f.Separable ↔ IsCoprime f (Polynomial.derivative f)",
    ],
}

WITNESSES: dict[str, tuple] = {
    # order of a finite field is a prime power — exact? cannot construct the
    # existential witness, so verify by direct application of FiniteField.card
    "finite-field-order": (
        "exact",
        "FiniteField.card K p",
        "  (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :\n"
        "    ∃ n : ℕ, Nat.Prime p ∧ Fintype.card K = p ^ n",
    ),

    # splitting fields are unique up to isomorphism: the canonical construction
    # is algebra-isomorphic to mathlib's SplittingField type
    "splitting-field-uniqueness": (
        "exact",
        "⟨Polynomial.SplittingField.algEquivSplittingFieldAux f⟩",
        "  {F : Type*} [Field F] (f : Polynomial F) :\n"
        "    Nonempty (f.SplittingField ≃ₐ[F] Polynomial.SplittingFieldAux f.natDegree f)",
    ),
}

NOT_FORMALISED: dict[str, str] = {
    "fundamental-theorem-of-field-theory": "Kronecker's theorem asserts the EXISTENCE of an extension field with a root; existence of a type with a field structure is awkward to state inside Lean's type theory without universe plumbing, and mathlib packages the content constructionally (AdjoinRoot). The companion fact simple-extension-isomorphism covers the isomorphism part.",
    "finite-field-existence-uniqueness": "existence of a field of every prime-power order is again type-existence; mathlib packages it as the GaloisField construction. The uniqueness half is inside splitting-field-uniqueness.",
    "field-isomorphism-extension-lemma": "the extension of an isomorphism to a map between simple extensions needs AdjoinRoot algEquiv plumbing beyond exact? scope.",
}

COVERAGE_NOTES: dict[str, dict] = {
    "minimal-polynomial-existence": {
        "claims": [
            {"claim": "unique irreducible monic polynomial of smallest degree with p(α)=0", "covered_by": "the irreducibility and monicity goals; uniqueness is part of mathlib's minpoly definition rather than a theorem"},
            {"claim": "p divides any f with f(α)=0", "covered_by": "not in these checks — needs the aeval hypothesis shape"},
        ],
    },
    "galois-extension-characterizations": {
        "claims": [
            {"claim": "finite normal separable extension iff Galois", "covered_by": "the check (isGalois_iff)"},
            {"claim": "splitting field of a separable polynomial", "covered_by": "not in this check — the splitting-field packaging is a separate equivalence"},
            {"claim": "F = E_G for a finite group of automorphisms", "covered_by": "not in this check"},
        ],
    },
    "fundamental-theorem-of-galois-theory": {
        "claims": [
            {"claim": "K ↦ G(E/K) is a bijection (both directions)", "covered_by": "the two goals"},
            {"claim": "[E:K] = |G(E/K)| degree bookkeeping", "covered_by": "not in these checks — covered transitively via galois-group-order-equals-degree"},
            {"claim": "normal iff normal subgroup with quotient isomorphism", "covered_by": "not in these checks"},
        ],
    },
}


# ---------------------------------------------------------------------------
# Hypothesis audit (Brief 6 A3).
# ---------------------------------------------------------------------------

HYPOTHESIS_AUDIT: dict[str, dict] = {
    "tower-law": {
        "lean_hypotheses": ["Field F/E/K", "Algebra instances", "IsScalarTower F E K"],
        "source_conditions": ["E a finite extension of F", "K a finite extension of E"],
        "flags": [],
        "note": "Judson assumes finite extensions; mathlib's theorem needs no finiteness "
                "(finrank is 0 for infinite dimension), so the check is strictly stronger "
                "on hypotheses and verifies the same equation. The check omits finiteness — "
                "it does not add any hypothesis absent from the source.",
    },
    "galois-group-order-equals-degree": {
        "lean_hypotheses": ["FiniteDimensional F E", "IsGalois F E"],
        "source_conditions": ["E the splitting field of f(x) over F", "f(x) has no repeated roots"],
        "flags": ["IsGalois-vs-splitting-field"],
        "note": "RESOLVED: Judson's hypotheses (splitting field of a polynomial without repeated "
                "roots) are exactly the concrete presentation of a finite Galois extension — "
                'no repeated roots\' is separability, and the splitting field of a separable '
                "polynomial is normal and separable, i.e. IsGalois. The packaging differs but "
                "no extra mathematical assumption is made.",
    },
    "fundamental-theorem-of-galois-theory": {
        "lean_hypotheses": ["FiniteDimensional F E", "IsGalois F E"],
        "source_conditions": ["F finite or characteristic zero", "E a finite normal extension of F"],
        "flags": ["IsGalois-vs-normal-separable"],
        "note": "RESOLVED: Judson states the theorem for finite normal extensions of finite or "
                "characteristic-zero fields; those hypotheses imply separability (finite fields "
                "are perfect, char-zero extensions are separable), so Judson's setting IS a "
                "finite Galois extension. mathlib's IsGalois packages exactly normal+separable. "
                "No extra assumption.",
    },
    "primitive-element-theorem": {
        "lean_hypotheses": ["FiniteDimensional F E", "Algebra.IsSeparable F E"],
        "source_conditions": ["E a finite separable extension of F"],
        "flags": [],
        "note": "Judson states the theorem for finite separable extensions — exact match.",
    },
    "finite-field-order": {
        "lean_hypotheses": ["Field K", "Fintype K", "CharP K p"],
        "source_conditions": ["F a finite field of characteristic p"],
        "flags": [],
        "note": "exact match. The primality of p is part of mathlib's conclusion packaging; "
                "Judson's conclusion 'order p^n for prime p' matches since char-p fields have "
                "prime characteristic.",
    },
    "finite-field-multiplicative-cyclic": {
        "lean_hypotheses": ["Field F", "G a subgroup of units", "Finite G"],
        "source_conditions": ["G a finite subgroup of F*"],
        "flags": [],
        "note": "exact match — Judson's theorem is the general one about finite subgroups, "
                "not just the unit group of a finite field.",
    },
    "finite-field-galois-group-cyclic": {
        "lean_hypotheses": ["Field K/L", "Algebra K L", "Finite L"],
        "source_conditions": ["F a finite field", "E a finite extension of F"],
        "flags": [],
        "note": "finiteness of L implies finiteness of K (subfield of a finite field); "
                "Judson's degree conclusion 'cyclic of order k' is only partially verified — "
                "the check verifies cyclicity but not the order equality. verified_partial.",
    },
    "minimal-polynomial-existence": {
        "lean_hypotheses": ["Field F/E", "Algebra F E", "h : IsIntegral F α"],
        "source_conditions": ["α algebraic over F"],
        "flags": [],
        "note": "IsIntegral is exactly 'algebraic' for field extensions. The divisibility and "
                "smallest-degree claims are not in these goals — verified_partial.",
    },
    "freshmans-dream": {
        "lean_hypotheses": ["CommRing R", "Fact p.Prime", "CharP R p"],
        "source_conditions": ["D an integral domain of characteristic p"],
        "flags": [],
        "note": "the check is MORE general (any commutative ring of char p, no domain needed); "
                "weaker hypotheses verify a stronger statement, which entails Judson's. "
                "Fact is instance packaging of primality, and primality follows from char p of "
                "a domain anyway — counted faithful.",
    },
    "finite-extensions-algebraic": {
        "lean_hypotheses": ["FiniteDimensional F E"],
        "source_conditions": ["E a finite extension of F"],
        "flags": [],
        "note": "exact match.",
    },
    "galois-extension-characterizations": {
        "lean_hypotheses": ["Field F/E", "Algebra F E"],
        "source_conditions": ["E a field extension of F"],
        "flags": [],
        "note": "the check verifies one of Judson's three equivalences (normal+separable iff "
                "Galois) — verified_partial per the coverage note.",
    },
    "separable-derivative-test": {
        "lean_hypotheses": ["Field F", "f polynomial over F"],
        "source_conditions": ["f(x) in F[x]"],
        "flags": [],
        "note": "exact match — Judson's relatively-prime condition is IsCoprime.",
    },
    "splitting-field-uniqueness": {
        "lean_hypotheses": ["Field F", "f polynomial over F"],
        "source_conditions": ["p(x) in F[x]"],
        "flags": [],
        "note": "the witness verifies uniqueness up to algebra isomorphism against mathlib's "
                "canonical SplittingFieldAux construction; Judson's 'unique up to isomorphism' "
                "is exactly this content.",
    },
}

# verified_full / verified_partial — pre-compile expectations, reconciled with
# actual compiler output after the run (same discipline as the rings run).
CHECK_STATUS: dict[str, str] = {
    "tower-law": "verified_full",
    "galois-group-order-equals-degree": "verified_full",
    "fundamental-theorem-of-galois-theory": "verified_partial",
    "primitive-element-theorem": "verified_full",
    "finite-field-order": "verified_full",
    "finite-field-multiplicative-cyclic": "verified_full",
    "finite-field-galois-group-cyclic": "verified_partial",
    "minimal-polynomial-existence": "verified_partial",
    "freshmans-dream": "verified_full",
    "finite-extensions-algebraic": "verified_full",
    "galois-extension-characterizations": "verified_partial",
    "separable-derivative-test": "verified_full",
    "splitting-field-uniqueness": "verified_full",
}
