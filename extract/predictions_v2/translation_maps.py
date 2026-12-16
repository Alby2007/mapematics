"""Brief 8 Part B — hand-authored dictionary entries with explicit translation maps.

Every entry is written by the agent before freeze 1. Tier-1 entries cite
mechanical evidence verified by verify_dictionary.py against the frozen
bridge outputs; tier-2 entries carry a justification paragraph instead
(field/linear algebra have no second author).

Translation map format:
  ambient_a / ambient_b: the ambient structure of each side, e.g.
    (G : Type*) [Group G]   ->   (R : Type*) [Ring R]
  substitutions: declaration-level replacements [[a_decl, b_decl], ...]
    using mathlib names, in longest-first application order
  notes: one line on what the translation does and does not capture
"""

# the shared group->ring ambient change, spelled out per entry as required
GR = ("(G : Type*) [Group G]", "(R : Type*) [Ring R]")

ENTRIES = [
    # ---------------- tier 1: group <-> ring, evidence-backed ----------------
    {
        "pair_id": "group-ring",
        "realizations_a": ['Group'], "realizations_b": ['Ring'],
        "layer_a": 'group', "layer_b": 'ring',
        "concept_a": "group", "concept_b": "ring",
        "tier": 1,
        "evidence": {"channel": "cross_jg_er", "best_score": 0.830, "approx_rank": 62,
                     "detail": "groups <-> intro_rings"},
        "ambient": list(GR),
        "substitutions": [
            ["Group", "Ring"], ["MonoidHom", "RingHom"], ["MulEquiv", "RingEquiv"],
            ["Subgroup", "Subring"], ["Submonoid", "Submonoid"],
        ],
        "notes": "the ambient pair itself: every other group<->ring translation uses this structure change; multiplication-only structure becomes two-operation structure",
    },
    {
        "pair_id": "subgroup-subring",
        "realizations_a": ['Subgroup'], "realizations_b": ['Subring'],
        "layer_a": 'subgroup', "layer_b": 'subring',
        "concept_a": "subgroup", "concept_b": "subring",
        "tier": 1,
        "evidence": {"channel": "cross_jg_er", "best_score": 0.823, "approx_rank": 89,
                     "detail": "subgroup <-> ernst-subring"},
        "ambient": list(GR),
        "substitutions": [
            ["Subgroup", "Subring"], ["Subgroup.closure", "Subring.closure"],
            ["Subgroup.mem_closure", "Subring.mem_closure"],
        ],
        "notes": "substructure closed under the ambient operations; subgroup inverses are replaced by ring negation and multiplication closure",
    },
    {
        "pair_id": "homomorphism-ringhomomorphism",
        "realizations_a": ['MonoidHom'], "realizations_b": ['RingHom'],
        "layer_a": 'homomorphism', "layer_b": 'ring-homomorphism',
        "concept_a": "homomorphism", "concept_b": "ring-homomorphism",
        "tier": 1,
        "evidence": {"channel": "cross_jg_er", "best_score": 0.881, "approx_rank": 3,
                     "detail": "homomorph <-> ernst-ring-homomorphism (also cross_eg_jr 0.831)"},
        "ambient": list(GR),
        "substitutions": [
            ["MonoidHom", "RingHom"], ["MonoidHom.map_mul", "RingHom.map_mul"],
            ["MonoidHom.map_one", "RingHom.map_one"], ["MonoidHom.ker", "RingHom.ker"],
            ["MonoidHom.range", "RingHom.range"],
        ],
        "notes": "structure-preserving maps; ring homomorphisms additionally preserve addition and (in the unital case) one",
    },
    {
        "pair_id": "kernel-ringkernel",
        "realizations_a": ['MonoidHom.ker'], "realizations_b": ['RingHom.ker'],
        "layer_a": 'kernel', "layer_b": 'ring-kernel',
        "concept_a": "kernel", "concept_b": "ring-kernel",
        "tier": 1,
        "evidence": {"channel": "cross_jg_er", "best_score": 0.885, "approx_rank": 2,
                     "detail": "kernel <-> ernst-ring-kernel (also cross_eg_jr 0.880)"},
        "ambient": list(GR),
        "substitutions": [
            ["MonoidHom.ker", "RingHom.ker"], ["MonoidHom.mem_ker", "RingHom.mem_ker"],
        ],
        "notes": "preimage of the identity element; group kernels are normal subgroups, ring kernels are ideals — the normal-subgroup/ideal pair does the substructure work",
    },
    {
        "pair_id": "isomorphism-ringisomorphism",
        "realizations_a": ['MulEquiv'], "realizations_b": ['RingEquiv'],
        "layer_a": 'isomorphism', "layer_b": 'ring-isomorphism',
        "concept_a": "isomorphism", "concept_b": "ring-isomorphism",
        "tier": 1,
        "evidence": {"channel": "cross_eg_jr", "best_score": 0.849, "approx_rank": 3,
                     "detail": "ernst-isomorphism-group <-> ring-isomorphism (also cross_jg_er 0.873)"},
        "ambient": list(GR),
        "substitutions": [
            ["MulEquiv", "RingEquiv"], ["MulEquiv.symm", "RingEquiv.symm"],
            ["MulEquiv.trans", "RingEquiv.trans"],
        ],
        "notes": "bijective structure-preserving maps with structure-preserving inverse",
    },
    {
        "pair_id": "normalsubgroup-ideal",
        "realizations_a": ['Subgroup.Normal'], "realizations_b": ['Ideal'],
        "layer_a": 'normal-subgroup', "layer_b": 'ideal',
        "concept_a": "normal-subgroup", "concept_b": "ideal",
        "tier": 1,
        "evidence": {"channel": "proofreuse", "best_score": 1.0, "approx_rank": 1,
                     "detail": "homomorph-theorem-1 <-> ring-kernel-is-ideal"},
        "evidence_note": "the proof-reuse pair links Judson's 'kernels are normal subgroups' theorem to the ring 'kernel is an ideal' theorem — direct evidence for the kernel-substructure role pairing; the statement channel independently shows normal <-> ernst-quotient-ring at rank 21 (0.850)",
        "ambient": list(GR),
        "substitutions": [
            ["Subgroup.Normal", "Ideal"], ["Subgroup.normal_ker", "RingHom.ker"],
        ],
        "notes": "the substructures that can be kernels — normality (conjugation-invariance) becomes absorption under multiplication by arbitrary ring elements",
    },
    {
        "pair_id": "quotientgroup-quotientring",
        "realizations_a": ['QuotientGroup.Quotient.group'], "realizations_b": ['Ideal.Quotient.instRingQuotient'],
        "layer_a": 'quotient-group', "layer_b": 'quotient-ring-exists',
        "concept_a": "quotient-group", "concept_b": "quotient-ring-exists",
        "tier": 1,
        "evidence": {"channel": "proofreuse", "best_score": 0.927, "approx_rank": 4,
                     "detail": "quotient-group <-> quotient-ring-exists"},
        "ambient": list(GR),
        "substitutions": [
            ["QuotientGroup.Quotient.group", "Ideal.Quotient.instRingQuotient"],
            ["QuotientGroup.mk'", "Ideal.Quotient.mk"],
        ],
        "notes": "the quotient construction by a kernel substructure; cosets of a normal subgroup become residue classes of an ideal",
    },
    {
        "pair_id": "firstisomorphism-firstisomorphism",
        "realizations_a": ['QuotientGroup.quotientKerEquivRange'], "realizations_b": ['RingHom.quotientKerEquivOfSurjective'],
        "layer_a": 'first-isomorphism-theorem', "layer_b": 'ring-first-isomorphism-theorem',
        "concept_a": "first-isomorphism-theorem", "concept_b": "ring-first-isomorphism-theorem",
        "tier": 1,
        "evidence": {"channel": "proofreuse", "best_score": 1.0, "approx_rank": 3,
                     "detail": "first-isomorphism-theorem <-> ring-first-isomorphism-theorem"},
        "ambient": list(GR),
        "substitutions": [
            ["QuotientGroup.quotientKerEquivRange", "RingHom.quotientKerEquivOfSurjective"],
            ["MonoidHom.ker", "RingHom.ker"],
        ],
        "notes": "G/ker phi ~= im phi in both disciplines; mathlib's ring form is stated for surjective maps with target the codomain",
    },
    {
        "pair_id": "canonicalhom-canonicalhom",
        "realizations_a": ["QuotientGroup.mk'"], "realizations_b": ['Ideal.Quotient.mk'],
        "layer_a": 'canonical-homomorphism', "layer_b": 'ring-canonical-homomorphism',
        "concept_a": "canonical-homomorphism", "concept_b": "ring-canonical-homomorphism",
        "tier": 1,
        "evidence": {"channel": "proofreuse", "best_score": 1.0, "approx_rank": 2,
                     "detail": "canonical-homomorphism <-> ring-canonical-homomorphism"},
        "ambient": list(GR),
        "substitutions": [
            ["QuotientGroup.mk'", "Ideal.Quotient.mk"],
        ],
        "notes": "the natural projection onto the quotient; surjective with kernel exactly the substructure",
    },
    {
        "pair_id": "units-ringunit",
        "realizations_a": ['Units'], "realizations_b": ['IsUnit'],
        "layer_a": 'group-of-units', "layer_b": 'ring-unit',
        "concept_a": "group-of-units", "concept_b": "ring-unit",
        "tier": 1,
        "evidence": {"channel": "cross_jg_er", "best_score": 0.824, "approx_rank": 84,
                     "detail": "group-of-units <-> ernst-ring-unit"},
        "ambient": list(GR),
        "substitutions": [
            ["Units", "IsUnit"], ["Units.instGroup", "IsUnit"],
        ],
        "notes": "invertible elements; the group-of-units construction Rˣ on the group side corresponds to the unit predicate/group on the ring side — asymmetric because rings already carry multiplication",
    },

    # ---------------- tier 2: field / linear algebra, agent-proposed ----------------
    # NEVER pooled with tier 1. Each carries its own justification.
    {
        "pair_id": "vectorspace-module",
        "realizations_a": ['Module'], "realizations_b": ['Module'],
        "layer_a": 'vector-space', "layer_b": None,
        "concept_a": "vector-space", "concept_b": "module",
        "tier": 2,
        "justification": ("A vector space is exactly a module over a field; the ring-theoretic "
                          "generalisation of the same notion is a module over a ring. Every "
                          "vector-space axiom is a module axiom verbatim — mathlib does not even "
                          "have a separate vector-space type, so translations in this direction "
                          "test how much of linear algebra survives weaker scalar structure."),
        "ambient": ["(V : Type*) [AddCommGroup V] [Module F V] with [Field F]",
                    "(M : Type*) [AddCommGroup M] [Module R M] with [Ring R]"],
        "substitutions": [
            ["Module F", "Module R"], ["Field F", "Ring R"],
        ],
        "notes": "the scalar structure weakens; multiplicative inverses of scalars are lost",
    },
    {
        "pair_id": "dimension-rank",
        "realizations_a": ['Module.finrank'], "realizations_b": ['Module.finrank'],
        "layer_a": 'dimension', "layer_b": None,
        "concept_a": "dimension", "concept_b": "module-rank",
        "tier": 2,
        "justification": ("Dimension of a vector space and rank of a module are the same invariant "
                          "in mathlib (Module.rank/Module.finrank are defined for all modules); "
                          "the textbook separation mirrors the field/ring divide. Predictions here "
                          "test which dimension theorems (basis cardinality invariance, "
                          "rank-nullity, tower law) hold for free or general modules over rings."),
        "ambient": ["(V : Type*) [AddCommGroup V] [Module F V] [Field F]",
                    "(M : Type*) [AddCommGroup M] [Module R M] [Ring R]"],
        "substitutions": [
            ["Module.finrank F", "Module.finrank R"], ["Module.rank F", "Module.rank R"],
            ["Module.Basis", "Module.Basis"],
        ],
        "notes": "same declarations on both sides in mathlib — the translation changes the scalar ring the instances are synthesized at, which is exactly where failures will appear",
    },
    {
        "pair_id": "lineartransformation-endomorphism",
        "realizations_a": ['LinearMap'], "realizations_b": ['Module.End'],
        "layer_a": 'linear-transformation', "layer_b": None,
        "concept_a": "linear-transformation", "concept_b": "module-endomorphism",
        "tier": 2,
        "justification": ("Linear transformations between vector spaces and linear maps between "
                          "modules share one mathlib declaration (LinearMap); the textbook concepts "
                          "are discipline-separated. This pair tests whether theorems proved for "
                          "vector-space endomorphisms (eigenvalue existence, minimal polynomial "
                          "properties) transfer to endomorphisms of free modules over rings."),
        "ambient": ["(V : Type*) [AddCommGroup V] [Module F V] [Field F]",
                    "(M : Type*) [AddCommGroup M] [Module R M] [Ring R]"],
        "substitutions": [
            ["LinearMap", "LinearMap"], ["Module.End F", "Module.End R"],
        ],
        "notes": "identical declaration, different instance synthesis — like dimension-rank the translation load sits in the scalars",
    },
    {
        "pair_id": "field-divisionring",
        "realizations_a": ['Field'], "realizations_b": ['DivisionRing'],
        "layer_a": 'field', "layer_b": None,
        "concept_a": "field", "concept_b": "division-ring",
        "tier": 2,
        "justification": ("Fields are commutative division rings. Judson treats commutativity as "
                          "part of being a field; mathlib separates Field from DivisionRing. This "
                          "pair tests which field theorems (primarily about polynomials, extensions "
                          "and roots) survive noncommutativity — a translation direction with real "
                          "mathematical content (polynomial root bounds fail without it)."),
        "ambient": ["(F : Type*) [Field F]", "(D : Type*) [DivisionRing D]"],
        "substitutions": [
            ["Field", "DivisionRing"],
        ],
        "notes": "commutativity dropped; multiplication no longer abelian so left/right distinctions appear",
    },
    {
        "pair_id": "finitefield-finitering",
        "realizations_a": ['Field'], "realizations_b": ['Ring'],
        "layer_a": None, "layer_b": None,
        "concept_a": "finite-field", "concept_b": "finite-ring",
        "tier": 2,
        "justification": ("The theorem that finite integral domains are fields is itself evidence "
                          "the pair plays the same role in finiteness arguments. Translations test "
                          "which finite-field theorems (cyclic units, Frobenius, subfield lattice) "
                          "hold for finite rings or finite domains."),
        "ambient": ["(F : Type*) [Field F] [Fintype F]", "(R : Type*) [Ring R] [Finite R]"],
        "substitutions": [
            ["Field", "Ring"], ["Fintype", "Finite"],
        ],
        "notes": "multiplicative inverses dropped while finiteness kept — most translations expected to fail, which is itself informative about where the analogy stops",
    },
    {
        "pair_id": "intermediatefield-subalgebra",
        "realizations_a": ['IntermediateField'], "realizations_b": ['Subalgebra'],
        "layer_a": None, "layer_b": None,
        "concept_a": "intermediate-field", "concept_b": "subalgebra",
        "tier": 2,
        "justification": ("Intermediate fields of an extension and subalgebras of an algebra play "
                          "the same structural role in their disciplines (subobjects closed under "
                          "the respective operations and the base structure). Translation tests "
                          "which lattice and degree properties of intermediate fields hold for "
                          "subalgebras."),
        "ambient": ["(F E : Type*) [Field F] [Field E] [Algebra F E]",
                    "(R S : Type*) [CommRing R] [CommRing S] [Algebra R S]"],
        "substitutions": [
            ["IntermediateField", "Subalgebra"], ["Field", "CommRing"],
        ],
        "notes": "the field inverse-closure is dropped; the ring-side partner is Subalgebra rather than bare Subring — documented choice since degree arguments need the base-ring action",
    },
    {
        "pair_id": "fractionfield-localization",
        "realizations_a": ['FractionRing'], "realizations_b": ['Localization'],
        "layer_a": 'field-of-fractions', "layer_b": None,
        "concept_a": "field-of-fractions", "concept_b": "localization",
        "tier": 2,
        "justification": ("The field of fractions of an integral domain is the universal ring in "
                          "which every nonzero element becomes invertible; localisation at a "
                          "multiplicative set is the same universal construction in generality — "
                          "mathlib literally defines FractionRing as a localization. The textbook "
                          "constructions are presented independently in the two disciplines."),
        "ambient": ["(R : Type*) [CommRing R] [IsDomain R]",
                    "(R : Type*) [CommRing R] (M : Submonoid R)"],
        "substitutions": [
            ["FractionRing", "Localization"], ["nonZeroDivisors", "Submonoid"],
        ],
        "notes": "the maximal multiplicative set (all nonzero elements) becomes an arbitrary one — translations generalise rather than transfer",
    },
    {
        "pair_id": "galoisgroup-algebraautomorphisms",
        "realizations_a": ['AlgEquiv'], "realizations_b": ['AlgEquiv'],
        "layer_a": 'galois-group', "layer_b": None,
        "concept_a": "galois-group", "concept_b": "algebra-automorphism-group",
        "tier": 2,
        "justification": ("The Galois group of a field extension and the automorphism group of a "
                          "ring extension are the same construction — algebra automorphisms under "
                          "composition — at different scalar structure. Translation tests which "
                          "Galois-theoretic counting arguments (order bounds, fixed rings) survive "
                          "when the base is a ring."),
        "ambient": ["(F E : Type*) [Field F] [Field E] [Algebra F E]",
                    "(R S : Type*) [CommRing R] [CommRing S] [Algebra R S]"],
        "substitutions": [
            ["AlgEquiv", "AlgEquiv"], ["Field", "CommRing"],
        ],
        "notes": "the automorphism object is literally shared (AlgEquiv); the translation again lives in the scalar structure",
    },
]

