"""Batch 5: tier-2 pairs — finite-field/finite-ring, intermediate-field/subalgebra,
fraction-field/localization, galois-group/algebra-automorphisms."""

CANDIDATES = [
    # ---------- finitefield-finitering (tier 2) ----------
    {
        "id": "t-fin-1",
        "pair_id": "finitefield-finitering",
        "source_decl": "finite_field_units_cyclic",
        "natural_language": "The group of units of a finite field is cyclic — translated directly to finite rings.",
        "lean_stmt": """theorem finite_ring_units_cyclic {R : Type*} [Ring R] [Finite R] :
    IsCyclic Rˣ""",
        "translation_note": "THE discriminating translation of this pair: false in general (ZMod 8 has units C2×C2) — exactly the kind of prediction whose failure marks the analogy boundary; no hypotheses dropped or added",
    },
    {
        "id": "t-fin-2",
        "pair_id": "finitefield-finitering",
        "source_decl": "finite_field_units_cyclic",
        "natural_language": "The group of units of a finite integral domain is cyclic.",
        "lean_stmt": """theorem finite_domain_units_cyclic {R : Type*} [CommRing R] [IsDomain R] [Finite R] :
    IsCyclic Rˣ""",
        "translation_note": "the hypothesis-repaired variant: finite domains ARE fields so this should retrodict — the pair tests whether the pipeline rediscovers the repair",
    },
    {
        "id": "t-fin-3",
        "pair_id": "finitefield-finitering",
        "source_decl": "FiniteField.order",
        "natural_language": "The cardinality of a finite field is a prime power — translated to finite domains.",
        "lean_stmt": """theorem finite_domain_card_primepow {R : Type*} [CommRing R] [IsDomain R] [Finite R] [Nontrivial R] :
    ∃ (p n : ℕ), Nat.Prime p ∧ n > 0 ∧ Nat.card R = p ^ n""",
        "translation_note": "prime-power cardinality: finite domains are fields so should hold; the finite-RING version without domain-ness is false (ZMod 6) and left untranslated deliberately",
    },
    {
        "id": "t-fin-4",
        "pair_id": "finitefield-finitering",
        "source_decl": "frobenius",
        "natural_language": "In a commutative ring of prime characteristic p, the Frobenius map x ↦ x^p is a ring homomorphism.",
        "lean_stmt": """theorem frobenius_ringhom_commring {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] :
    ∃ (f : R →+* R), ∀ x, f x = x ^ p""",
        "translation_note": "Frobenius endomorphism — the finite-field concept translated to its natural ring generality; freshman's dream content",
    },
    {
        "id": "t-fin-5",
        "pair_id": "finitefield-finitering",
        "source_decl": "frobenius_injective",
        "natural_language": "The Frobenius endomorphism of a finite ring of prime characteristic is injective.",
        "lean_stmt": """theorem frobenius_injective_finite {R : Type*} [CommRing R] [Finite R] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP R p] :
    Function.Injective (fun x : R => x ^ p)""",
        "translation_note": "Frobenius injectivity — true in fields since kernels are trivial in domains, but finite rings have nilpotents; a discriminating prediction expected to fail for rings with nilpotents yet possibly true finite-wise — testing tells",
    },
    {
        "id": "t-fin-6",
        "pair_id": "finitefield-finitering",
        "source_decl": "finite_field_subfields",
        "natural_language": "A finite commutative ring of prime-power cardinality has a subring of cardinality p.",
        "lean_stmt": """theorem finite_ring_prime_subring {R : Type*} [CommRing R] [Finite R] [Nontrivial R]
    (p n : ℕ) [Fact (Nat.Prime p)] (h : Nat.card R = p ^ n) :
    ∃ (S : Subring R), Nat.card S = p""",
        "translation_note": "prime-subfield existence became prime-subring existence — the characteristic argument survives since the Z-algebra structure is shared",
    },

    # ---------- intermediatefield-subalgebra (tier 2) ----------
    {
        "id": "t-int-1",
        "pair_id": "intermediatefield-subalgebra",
        "source_decl": "IntermediateField.mem_bot",
        "natural_language": "Subalgebras are closed under the algebra operations and contain the base ring image.",
        "lean_stmt": """theorem subalgebra_contains_base {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T : Subalgebra R S) (r : R) :
    algebraMap R S r ∈ T""",
        "translation_note": "intermediate fields contain the base field became subalgebras contain the base image — verbatim structural content",
    },
    {
        "id": "t-int-2",
        "pair_id": "intermediatefield-subalgebra",
        "source_decl": "IntermediateField.intermediate_field_lattice",
        "natural_language": "The intersection of two subalgebras is a subalgebra.",
        "lean_stmt": """theorem subalgebra_inf {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T U : Subalgebra R S) :
    ∃ (V : Subalgebra R S), ∀ x, x ∈ V ↔ x ∈ T ∧ x ∈ U""",
        "translation_note": "lattice closure under intersection, direct analogue",
    },
    {
        "id": "t-int-3",
        "pair_id": "intermediatefield-subalgebra",
        "source_decl": "IntermediateField.finrank_le",
        "natural_language": "For an intermediate field K of a finite extension E/F, the degree of K over F divides nothing in general — translated as monotone rank inequality for subalgebras free over the base.",
        "lean_stmt": """theorem subalgebra_finrank_le {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (T : Subalgebra R S) [Module.Free R T] [Module.Finite R T] :
    Module.finrank R T ≤ Module.finrank R S""",
        "translation_note": "dimension monotonicity for intermediate objects — needs freeness on both sides over rings, documented strengthening",
    },
    {
        "id": "t-int-4",
        "pair_id": "intermediatefield-subalgebra",
        "source_decl": "adjoin_simple",
        "natural_language": "The subalgebra generated by a single element is the image of the polynomial ring R[X] under evaluation.",
        "lean_stmt": """theorem adjoin_eq_eval_image {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    ∃ (f : Polynomial R →ₐ[R] S), ∀ y, y ∈ Algebra.adjoin R {x} ↔ ∃ p, f p = y""",
        "translation_note": "simple-adjoin-as-polynomial-image — the universal property of polynomial rings is ring-general so this should transfer intact",
    },

    # ---------- fractionfield-localization (tier 2) ----------
    {
        "id": "t-frac-1",
        "pair_id": "fractionfield-localization",
        "source_decl": "FractionRing.isField",
        "natural_language": "The localization of a commutative ring at the complement of a prime ideal is a local ring.",
        "lean_stmt": """theorem localization_at_prime_local {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    ∃ (_ : IsLocalRing (Localization P.primeCompl)), True""",
        "translation_note": "fraction-field-is-a-field became localization-at-prime-is-local — the maximality of the inverted set controls what the result is",
    },
    {
        "id": "t-frac-2",
        "pair_id": "fractionfield-localization",
        "source_decl": "FractionRing.injective",
        "natural_language": "The canonical map from a ring to its localization at a monoid not containing zero divisors is injective.",
        "lean_stmt": """theorem localization_injective_nonzerodivisors {R : Type*} [CommRing R]
    (M : Submonoid R) (h : ∀ m ∈ M, ∀ x : R, m * x = 0 → x = 0) :
    Function.Injective (algebraMap R (Localization M))""",
        "translation_note": "injectivity of the fraction-field embedding became injectivity when no zero divisors are inverted — the hypothesis generalizes the domain condition",
    },
    {
        "id": "t-frac-3",
        "pair_id": "fractionfield-localization",
        "source_decl": "FractionRing.universal",
        "natural_language": "Any ring homomorphism inverting all elements of a submonoid M factors through the localization at M.",
        "lean_stmt": """theorem localization_universal {R : Type*} [CommRing R] (M : Submonoid R)
    {T : Type*} [CommRing T] (f : R →+* T) (hf : ∀ m ∈ M, IsUnit (f m)) :
    ∃ (g : Localization M →+* T), ∀ x, g (algebraMap R (Localization M) x) = f x""",
        "translation_note": "the universal property verbatim — it IS the definition of localization, so this tests instance/infrastructure availability rather than truth",
    },
    {
        "id": "t-frac-4",
        "pair_id": "fractionfield-localization",
        "source_decl": "FractionRing.exists_iff_ne_zero",
        "natural_language": "Every element of a localization is a fraction: a quotient of a ring element by a monoid element.",
        "lean_stmt": """theorem localization_is_fraction {R : Type*} [CommRing R] (M : Submonoid R)
    (z : Localization M) :
    ∃ (x : R) (m : M), z * algebraMap R (Localization M) m = algebraMap R (Localization M) x""",
        "translation_note": "fraction representation — cross-multiplied form to avoid division notation",
    },

    # ---------- galoisgroup-algebraautomorphisms (tier 2) ----------
    {
        "id": "t-gal-1",
        "pair_id": "galoisgroup-algebraautomorphisms",
        "source_decl": "AlgEquiv.group",
        "natural_language": "The algebra automorphisms of a ring extension form a group under composition.",
        "lean_stmt": """theorem algaut_group_ring {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    ∃ (_ : Group (S ≃ₐ[R] S)), True""",
        "translation_note": "Galois group is a group — verbatim since the construction is shared; tests instance availability",
    },
    {
        "id": "t-gal-2",
        "pair_id": "galoisgroup-algebraautomorphisms",
        "source_decl": "card_aut_eq_finrank_galois",
        "natural_language": "For a finite free ring extension, the number of algebra automorphisms is at most the rank of the extension.",
        "lean_stmt": """theorem card_aut_le_finrank_ring {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] [Nontrivial S] :
    Nat.card (S ≃ₐ[R] S) ≤ Module.finrank R S ∨ Module.finrank R S = 0""",
        "translation_note": "the automorphism-count bound — the Galois-group order bound translated with domain hypotheses; the disjunction guards the trivial algebra degeneracy, documented",
    },
    {
        "id": "t-gal-3",
        "pair_id": "galoisgroup-algebraautomorphisms",
        "source_decl": "fixed_field",
        "natural_language": "The fixed set of a group of algebra automorphisms is a subalgebra.",
        "lean_stmt": """theorem fixed_set_subalgebra {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (G : Type*) [Group G] [Fintype G] (φ : G →* (S ≃ₐ[R] S)) :
    ∃ (T : Subalgebra R S), ∀ x, x ∈ T ↔ ∀ g : G, (φ g) x = x""",
        "translation_note": "fixed fields became fixed subalgebras — the Galois correspondence infrastructure transferred",
    },
    {
        "id": "t-gal-4",
        "pair_id": "galoisgroup-algebraautomorphisms",
        "source_decl": "finite_dimensional_aut_group",
        "natural_language": "For a finite free ring extension, the algebra automorphism group is finite.",
        "lean_stmt": """theorem aut_finite_ring_extension {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] :
    Finite (S ≃ₐ[R] S)""",
        "translation_note": "finiteness of the automorphism group — replaces the withdrawn IsGalois formulation (IsGalois is field-only in mathlib; the ring version cannot even be stated, itself a small hole finding recorded for findings-8)",
    },
]
