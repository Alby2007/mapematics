"""Batch 2: normal-subgroup/ideal, quotient, first-iso, canonical-hom,
isomorphism, subgroup-subring, units pairs."""

CANDIDATES = [
    # ---------- normalsubgroup-ideal (tier 1, evidence 1.0 proofreuse) ----------
    {
        "id": "t-norm-1",
        "pair_id": "normalsubgroup-ideal",
        "source_decl": "MonoidHom.normal_ker",
        "natural_language": "The kernel of a ring homomorphism is an ideal of the domain.",
        "lean_stmt": """theorem ring_kernel_is_ideal {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (I : Ideal R), ∀ x, x ∈ I ↔ f x = 0""",
        "translation_note": "'kernels are normal subgroups' became 'kernels are ideals' — the kernel-substructure correspondence itself",
    },
    {
        "id": "t-norm-2",
        "pair_id": "normalsubgroup-ideal",
        "source_decl": "Subgroup.Normal.conj_mem",
        "natural_language": "Ideals absorb multiplication by arbitrary ring elements: if x is in I then r * x is in I for any ring element r.",
        "lean_stmt": """theorem ideal_absorb_mul {R : Type*} [Ring R] (I : Ideal R) (x : R) (hx : x ∈ I) (r : R) :
    r * x ∈ I""",
        "translation_note": "conjugation-invariance (r x r⁻¹ ∈ H) becomes absorption (r x ∈ I) — the multiplicative closure replacing normal closure",
    },
    {
        "id": "t-norm-3",
        "pair_id": "normalsubgroup-ideal",
        "source_decl": "Subgroup.normal_of_surjective",
        "natural_language": "The image of an ideal under a surjective ring homomorphism is an ideal.",
        "lean_stmt": """theorem ideal_map_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) :
    ∃ (J : Ideal S), ∀ y, y ∈ J ↔ ∃ x ∈ I, f x = y""",
        "translation_note": "normality-preservation under surjection becomes ideal-preservation under surjection — note the surjectivity hypothesis is retained faithfully",
    },
    {
        "id": "t-norm-4",
        "pair_id": "normalsubgroup-ideal",
        "source_decl": "Subgroup.Normal.comap",
        "natural_language": "The preimage of an ideal under a ring homomorphism is an ideal.",
        "lean_stmt": """theorem ideal_comap_is_ideal {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (J : Ideal S) :
    ∃ (I : Ideal R), ∀ x, x ∈ I ↔ f x ∈ J""",
        "translation_note": "normal subgroups closed under preimage became ideals closed under preimage",
    },
    {
        "id": "t-norm-5",
        "pair_id": "normalsubgroup-ideal",
        "source_decl": "Subgroup.Normal.conjAct_fixed_point",
        "natural_language": "The intersection of two ideals is an ideal.",
        "lean_stmt": """theorem ideal_inter_is_ideal {R : Type*} [Ring R] (I J : Ideal R) :
    ∃ (K : Ideal R), ∀ x, x ∈ K ↔ x ∈ I ∧ x ∈ J""",
        "translation_note": "closure of normal subgroups under intersection became closure of ideals under intersection",
    },
    {
        "id": "t-norm-6",
        "pair_id": "normalsubgroup-ideal",
        "source_decl": "Subgroup.normal_core",
        "natural_language": "Every ideal is contained in a maximal proper ideal if the ring is nontrivial (the ring analogue of maximal normal subgroups).",
        "lean_stmt": """theorem ideal_exists_maximal {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (M : Ideal R), M ≠ ⊤ ∧ ∀ I : Ideal R, M ≤ I → I = M ∨ I = ⊤""",
        "translation_note": "existence of maximal normal subgroups (for finite groups) became existence of maximal ideals — a genuinely different proof burden (Krull), exactly what testing should measure",
    },

    # ---------- quotientgroup-quotientring (tier 1, proofreuse 0.927) ----------
    {
        "id": "t-quot-1",
        "pair_id": "quotientgroup-quotientring",
        "source_decl": "QuotientGroup.Quotient.group",
        "natural_language": "The quotient of a ring by an ideal is itself a ring.",
        "lean_stmt": """theorem quotient_ring_is_ring {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (_ : Ring (R ⧸ I)), True""",
        "translation_note": "quotient-group existence became quotient-ring existence — the existential-over-instance form avoids circularity with the instance itself",
    },
    {
        "id": "t-quot-2",
        "pair_id": "quotientgroup-quotientring",
        "source_decl": "QuotientGroup.mk'_surjective",
        "natural_language": "The natural projection from a ring onto its quotient by an ideal is surjective.",
        "lean_stmt": """theorem quotient_mk_surjective {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    Function.Surjective (Ideal.Quotient.mk I)""",
        "translation_note": "surjectivity of the canonical projection, direct analogue",
    },
    {
        "id": "t-quot-3",
        "pair_id": "quotientgroup-quotientring",
        "source_decl": "QuotientGroup.eq'_iff_mem",
        "natural_language": "Two ring elements are equal in the quotient by I if and only if their difference lies in I.",
        "lean_stmt": """theorem quotient_eq_iff_mem {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] (x y : R) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ x - y ∈ I""",
        "translation_note": "coset equality via x y⁻¹ ∈ H became residue equality via x - y ∈ I — the group quotient criterion translating to the ring one",
    },
    {
        "id": "t-quot-4",
        "pair_id": "quotientgroup-quotientring",
        "source_decl": "QuotientGroup.mk'_ker",
        "natural_language": "The kernel of the natural projection onto the quotient ring is exactly the ideal I.",
        "lean_stmt": """theorem quotient_mk_ker {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    RingHom.ker (Ideal.Quotient.mk I) = I""",
        "translation_note": "kernel-of-projection-is-the-normal-subgroup became kernel-of-projection-is-the-ideal — the exactness property of quotients in both disciplines",
    },

    # ---------- firstisomorphism-firstisomorphism (tier 1, proofreuse 1.0) ----------
    {
        "id": "t-fiso-1",
        "pair_id": "firstisomorphism-firstisomorphism",
        "source_decl": "QuotientGroup.quotientKerEquivRange",
        "natural_language": "For a surjective ring homomorphism f : R →+* S, the quotient of R by the kernel of f is ring-isomorphic to S.",
        "lean_stmt": """theorem first_isomorphism_ring {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    Nonempty ((R ⧸ RingHom.ker f) ≃+* S)""",
        "translation_note": "the first isomorphism theorem itself — group version becomes ring version; expected to retrodict onto RingHom.quotientKerEquivOfSurjective",
    },
    {
        "id": "t-fiso-2",
        "pair_id": "firstisomorphism-firstisomorphism",
        "source_decl": "QuotientGroup.quotientKerEquivOfSurjective",
        "natural_language": "For any ring homomorphism f, the quotient of the domain by the kernel embeds in the codomain.",
        "lean_stmt": """theorem quotient_ker_embeds {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (i : (R ⧸ RingHom.ker f) →+* S), Function.Injective i""",
        "translation_note": "the injective-half of the first isomorphism theorem — image factorisation without surjectivity",
    },
    {
        "id": "t-fiso-3",
        "pair_id": "firstisomorphism-firstisomorphism",
        "source_decl": "MonoidHom.ker_eq_bot_of_injective_iso",
        "natural_language": "If the kernel of a ring homomorphism f is the zero ideal and f is surjective, then f is a ring isomorphism.",
        "lean_stmt": """theorem ring_iso_of_ker_bot_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hk : RingHom.ker f = ⊥) (hs : Function.Surjective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x""",
        "translation_note": "trivial-kernel-plus-surjective-implies-isomorphism — the corollary form of the first isomorphism theorem in both disciplines",
    },

    # ---------- canonicalhom-canonicalhom (tier 1, proofreuse 1.0) ----------
    {
        "id": "t-can-1",
        "pair_id": "canonicalhom-canonicalhom",
        "source_decl": "QuotientGroup.mk'",
        "natural_language": "The natural projection of a ring onto its quotient by an ideal is a ring homomorphism.",
        "lean_stmt": """theorem quotient_mk_is_ringhom {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∃ (f : R →+* (R ⧸ I)), ∀ x, f x = Ideal.Quotient.mk I x""",
        "translation_note": "the canonical homomorphism is a homomorphism — projection-as-ring-hom",
    },
    {
        "id": "t-can-2",
        "pair_id": "canonicalhom-canonicalhom",
        "source_decl": "QuotientGroup.mk'_eq_one_iff",
        "natural_language": "An element x maps to zero in the quotient ring if and only if x lies in the ideal.",
        "lean_stmt": """theorem quotient_mk_eq_zero_iff {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] (x : R) :
    Ideal.Quotient.mk I x = 0 ↔ x ∈ I""",
        "translation_note": "x maps to identity iff x in the normal subgroup — became x maps to zero iff x in the ideal",
    },

    # ---------- isomorphism-ringisomorphism (tier 1, evidence 0.849) ----------
    {
        "id": "t-iso-1",
        "pair_id": "isomorphism-ringisomorphism",
        "source_decl": "MulEquiv.symm",
        "natural_language": "The inverse of a ring isomorphism is a ring isomorphism.",
        "lean_stmt": """theorem ringiso_symm {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    ∃ (e2 : S ≃+* R), ∀ x y, e2 (e x) = x ∧ e (e2 y) = y""",
        "translation_note": "symmetry of isomorphism — multiplicative equivalence inverse became ring equivalence inverse",
    },
    {
        "id": "t-iso-2",
        "pair_id": "isomorphism-ringisomorphism",
        "source_decl": "MulEquiv.trans",
        "natural_language": "The composition of two ring isomorphisms is a ring isomorphism.",
        "lean_stmt": """theorem ringiso_trans {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (e1 : R ≃+* S) (e2 : S ≃+* T) :
    ∃ (e3 : R ≃+* T), ∀ x, e3 x = e2 (e1 x)""",
        "translation_note": "transitivity of isomorphism, direct structural analogue",
    },
    {
        "id": "t-iso-3",
        "pair_id": "isomorphism-ringisomorphism",
        "source_decl": "MulEquiv.ofBijective",
        "natural_language": "A bijective ring homomorphism is a ring isomorphism.",
        "lean_stmt": """theorem ringiso_of_bijective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Bijective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x""",
        "translation_note": "bijective homomorphism yields isomorphism — same promotion shape in both disciplines",
    },
    {
        "id": "t-iso-4",
        "pair_id": "isomorphism-ringisomorphism",
        "source_decl": "MulEquiv.map_one_inv",
        "natural_language": "A ring isomorphism preserves the multiplicative identity and inverses of units.",
        "lean_stmt": """theorem ringiso_map_one_inv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    e 1 = 1 ∧ ∀ (x : R) (hx : IsUnit x), ∃ y, x * y = 1 ∧ e x * e y = 1""",
        "translation_note": "isomorphisms preserve identity and inverses — the inverse part uses ring units on both sides since rings have noninvertible elements",
    },
]

