"""Hand-written transfer candidates — batch 1: kernel, homomorphism, quotient,
normal-subgroup/ideal, first-isomorphism, canonical-homomorphism pairs.
Each entry authored semantically against the frozen translation maps.
lean_stmt must elaborate with sorry; variable naming conventional."""

CANDIDATES = [
    # ---------- kernel-ringkernel (tier 1, evidence 0.885) ----------
    {
        "id": "t-ker-1",
        "pair_id": "kernel-ringkernel",
        "source_decl": "MonoidHom.ker_eq_bot_iff",
        "natural_language": "A ring homomorphism is injective if and only if its kernel is the zero ideal.",
        "lean_stmt": """theorem ring_ker_eq_bot_iff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    RingHom.ker f = ⊥ ↔ Function.Injective f""",
        "translation_note": "MonoidHom.ker became RingHom.ker; trivial subgroup bottom became zero ideal bottom; group hom became ring hom",
    },
    {
        "id": "t-ker-2",
        "pair_id": "kernel-ringkernel",
        "source_decl": "MonoidHom.ker_eq_top_iff",
        "natural_language": "A ring homomorphism has kernel the whole ring (top ideal) if and only if it maps every element to zero.",
        "lean_stmt": """theorem ring_ker_eq_top_iff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    RingHom.ker f = ⊤ ↔ ∀ x, f x = 0""",
        "translation_note": "kernel-as-subgroup equality becomes kernel-as-ideal equality; 'f is the trivial homomorphism' became 'f maps everything to zero' because the zero map is not a unital ring homomorphism — the zero-map obstruction found at gate attempt 2 is documented in findings",
    },
    {
        "id": "t-ker-3",
        "pair_id": "kernel-ringkernel",
        "source_decl": "MonoidHom.ker_id",
        "natural_language": "The kernel of the identity ring homomorphism is the zero ideal.",
        "lean_stmt": """theorem ring_ker_id (R : Type*) [Ring R] :
    RingHom.ker (RingHom.id R) = ⊥""",
        "translation_note": "identity monoid homomorphism became identity ring homomorphism",
    },
    {
        "id": "t-ker-4",
        "pair_id": "kernel-ringkernel",
        "source_decl": "MonoidHom.ker_comp_of_injective",
        "natural_language": "For ring homomorphisms f and g with g injective, the kernel of g.comp f equals the kernel of f.",
        "lean_stmt": """theorem ring_ker_comp_of_injective {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) (hg : Function.Injective g) :
    RingHom.ker (g.comp f) = RingHom.ker f""",
        "translation_note": "composition of monoid homs became composition of ring homs; kernel subgroup equality became ideal equality",
    },
    {
        "id": "t-ker-5",
        "pair_id": "kernel-ringkernel",
        "source_decl": "MonoidHom.ker_le_comap",
        "natural_language": "The kernel of a ring homomorphism f is contained in the preimage under f of any ideal of the codomain.",
        "lean_stmt": """theorem ring_ker_le_comap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (I : Ideal S) :
    RingHom.ker f ≤ Ideal.comap f I""",
        "translation_note": "subgroup comap became ideal comap; subgroup order became ideal order",
    },
    {
        "id": "t-ker-6",
        "pair_id": "kernel-ringkernel",
        "source_decl": "MonoidHom.mem_ker",
        "natural_language": "An element x of the domain lies in the kernel of a ring homomorphism f if and only if f x = 0.",
        "lean_stmt": """theorem ring_mem_ker {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    x ∈ RingHom.ker f ↔ f x = 0""",
        "translation_note": "membership in the kernel subgroup became membership in the kernel ideal; f x = 1 became f x = 0",
    },

    # ---------- homomorphism-ringhomomorphism (tier 1, evidence 0.881) ----------
    {
        "id": "t-hom-1",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.map_mul",
        "natural_language": "A ring homomorphism preserves multiplication: f (x * y) = f x * f y.",
        "lean_stmt": """theorem ringhom_map_mul {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x y : R) :
    f (x * y) = f x * f y""",
        "translation_note": "multiplication preservation is shared by both hom types; the ring version is an axiom-projected lemma like the group version",
    },
    {
        "id": "t-hom-2",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.map_one",
        "natural_language": "A ring homomorphism preserves one: f 1 = 1.",
        "lean_stmt": """theorem ringhom_map_one {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f 1 = 1""",
        "translation_note": "one-preservation direct analogue; ring homs additionally preserve zero and addition, which the group side cannot state",
    },
    {
        "id": "t-hom-3",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.comp_assoc",
        "natural_language": "Composition of ring homomorphisms is associative.",
        "lean_stmt": """theorem ringhom_comp_assoc {R S T U : Type*} [Ring R] [Ring S] [Ring T] [Ring U]
    (f : R →+* S) (g : S →+* T) (h : T →+* U) :
    (h.comp g).comp f = h.comp (g.comp f)""",
        "translation_note": "associativity of composition, same shape with ring hom composition",
    },
    {
        "id": "t-hom-4",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.comp_id",
        "natural_language": "Composing a ring homomorphism on the right with the identity gives the homomorphism itself.",
        "lean_stmt": """theorem ringhom_comp_id {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f.comp (RingHom.id R) = f""",
        "translation_note": "identity-composition law, ring hom version",
    },
    {
        "id": "t-hom-5",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.map_inv",
        "natural_language": "A ring homomorphism preserves additive inverses: f (-x) = -f x.",
        "lean_stmt": """theorem ringhom_map_neg {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (-x) = -f x""",
        "translation_note": "multiplicative inverse in groups becomes additive inverse (negation) in rings — the inversion operation of each discipline",
    },
    {
        "id": "t-hom-6",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.map_pow",
        "natural_language": "A ring homomorphism preserves natural powers: f (x ^ n) = f x ^ n.",
        "lean_stmt": """theorem ringhom_map_pow {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) (n : ℕ) :
    f (x ^ n) = f x ^ n""",
        "translation_note": "power preservation direct analogue in both disciplines",
    },
    {
        "id": "t-hom-7",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.eq_iff",
        "natural_language": "Two ring homomorphisms are equal if and only if they agree on all inputs.",
        "lean_stmt": """theorem ringhom_eq_iff {R S : Type*} [Ring R] [Ring S] (f g : R →+* S) :
    f = g ↔ ∀ x, f x = g x""",
        "translation_note": "extensionality for homomorphisms, discipline-independent shape",
    },
    {
        "id": "t-hom-8",
        "pair_id": "homomorphism-ringhomomorphism",
        "source_decl": "MonoidHom.range",
        "natural_language": "The range of a ring homomorphism is a subring of the codomain.",
        "lean_stmt": """theorem ringhom_range_subring {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    ∃ (s : Subring S), ∀ y, y ∈ s ↔ ∃ x, f x = y""",
        "translation_note": "range-as-subgroup becomes range-as-subring — the existential form keeps the statement honest about what 'is a subring' means",
    },
]
