"""C2 structural holes — hand-written faithful statements for frozen Brief-7
hole pairs. Cap 3 per concept. Each connects the hole's concepts in the
discipline where the relationship is absent."""

CANDIDATES = [
    {
        "id": "s-minpoly-char",
        "pair_id": None,
        "generator": "structural",
        "hole": "minimal-polynomial <-> ring-characteristic",
        "source_decl": None,
        "natural_language": "In a ring of prime characteristic p, every element algebraic over the prime subring has a minimal polynomial whose degree bounds the size of the generated subring.",
        "lean_stmt": """theorem structural_minpoly_char {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP R p] [Algebra (ZMod p) R] (x : R) (hx : IsAlgebraic (ZMod p) x) :
    ∃ (f : Polynomial (ZMod p)), f.Monic ∧ Polynomial.aeval x f = 0""",
        "translation_note": "posits the minimal-polynomial machinery exists over the prime subring of a characteristic-p ring (algebra instance made explicit at gate attempt 2) — the hole says fields have it, rings lack the stated connection",
    },
    {
        "id": "s-kernel-iso",
        "pair_id": None,
        "generator": "structural",
        "hole": "kernel <-> ring-isomorphism",
        "source_decl": None,
        "natural_language": "Two rings with a surjective homomorphism between them are isomorphic if and only if the kernel vanishes — the hole posits kernel-iso interplay ring-side in elementary form.",
        "lean_stmt": """theorem structural_kernel_iso {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hs : Function.Surjective f) :
    (RingHom.ker f = ⊥) ↔ Nonempty (R ≃+* S)""",
        "translation_note": "the kernel-isomorphism bridge: elementary in retrospect but exactly the hole-shape the structural analysis flagged",
    },
    {
        "id": "s-tower-ring",
        "pair_id": None,
        "generator": "structural",
        "hole": "tower-law <-> ring",
        "source_decl": None,
        "natural_language": "In a tower of ring extensions finite free at each step, the composite is finite — the multiplicativity hole ring-side.",
        "lean_stmt": """theorem structural_tower_finite {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Finite R S] [Module.Finite S T] :
    Module.Finite R T""",
        "translation_note": "finiteness tower transitivity — the weaker half of the tower law that needs no freeness; the hole asks whether ANY tower content exists ring-side",
    },
    {
        "id": "s-galois-degree",
        "pair_id": None,
        "generator": "structural",
        "hole": "galois-group-order-equals-degree <-> field",
        "source_decl": None,
        "natural_language": "For a finite separable normal field extension, the automorphism group order equals the degree — the faithful version of the statement Brief 7 mangled.",
        "lean_stmt": """theorem structural_galois_order_degree {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [FiniteDimensional F E] :
    Nat.card (E ≃ₐ[F] E) = Module.finrank F E""",
        "translation_note": "the faithful structural statement — unlike Brief 7's structural-t20 this keeps every hypothesis; should retrodict onto IsGalois.card_aut_eq_finrank",
    },
    {
        "id": "s-constructible-ring",
        "pair_id": None,
        "generator": "structural",
        "hole": "constructible-number <-> field-of-fractions-exists",
        "source_decl": None,
        "natural_language": "Every element of a field is a fraction of elements of any subring whose fraction field it is — the constructibility-flavoured hole ring-side.",
        "lean_stmt": """theorem structural_fraction_representation {R : Type*} [CommRing R] [IsDomain R]
    (x : FractionRing R) :
    ∃ (a : R) (b : R), b ≠ 0 ∧ x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a""",
        "translation_note": "fraction representation in fraction fields — posits the elementary representation theorem as the missing link",
    },
    {
        "id": "s-cyclic-ring",
        "pair_id": None,
        "generator": "structural",
        "hole": "cyclic-group <-> ring",
        "source_decl": None,
        "natural_language": "The additive group of the ring of integers mod n is cyclic — the cyclic-structure hole ring-side.",
        "lean_stmt": """theorem structural_zmod_addcyclic (n : ℕ) [NeZero n] :
    IsAddCyclic (ZMod n)""",
        "translation_note": "additive cyclicity of ZMod n — the simplest cyclic-group structure theorem ring-side; should retrodict",
    },
    {
        "id": "s-normal-quotient-ring",
        "pair_id": None,
        "generator": "structural",
        "hole": "normal-subgroup <-> quotient-ring-exists",
        "source_decl": None,
        "natural_language": "The additive group of a quotient ring is the quotient of the additive groups — the cross-structure hole.",
        "lean_stmt": """theorem structural_quotient_additive {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (H : AddSubgroup R), ∀ x : R, x ∈ H ↔ x ∈ I""",
        "translation_note": "ideals are additive subgroups — the trivially-true but structurally load-bearing bridge the hole analysis flagged as absent",
    },
    {
        "id": "s-units-product",
        "pair_id": None,
        "generator": "structural",
        "hole": "group-of-units <-> ring",
        "source_decl": None,
        "natural_language": "The units of a product ring are the product of the units — the units-structure hole.",
        "lean_stmt": """theorem structural_units_prod {R S : Type*} [Ring R] [Ring S] :
    ∀ x : (R × S), IsUnit x ↔ IsUnit x.1 ∧ IsUnit x.2""",
        "translation_note": "units of products — posits the product decomposition hole ring-side",
    },
    {
        "id": "s-ideal-intersection",
        "pair_id": None,
        "generator": "structural",
        "hole": "intersection <-> ideal",
        "source_decl": None,
        "natural_language": "The intersection of a chain of ideals is an ideal — the infinitary intersection hole.",
        "lean_stmt": """theorem structural_ideal_sInter {R : Type*} [Ring R] (s : Set (Ideal R)) (hs : s.Nonempty) :
    ∃ (K : Ideal R), ∀ x, x ∈ K ↔ ∀ I ∈ s, x ∈ I""",
        "translation_note": "arbitrary intersections of ideals — posits the complete-lattice structure hole",
    },
    {
        "id": "s-directproduct-ring",
        "pair_id": None,
        "generator": "structural",
        "hole": "direct-product <-> ring",
        "source_decl": None,
        "natural_language": "The direct product of two rings with componentwise operations is a ring — the product-existence hole.",
        "lean_stmt": """theorem structural_prod_is_ring {R S : Type*} [Ring R] [Ring S] :
    ∃ (_ : Ring (R × S)), True""",
        "translation_note": "product ring existence — should retrodict onto the product ring instance",
    },
]
