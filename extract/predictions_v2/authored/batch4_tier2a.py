"""Batch 4: tier-2 pairs — vector-space/module, dimension/rank, linear
transformations, field/division-ring. Translations move field/linear
statements to the ring side."""

CANDIDATES = [
    # ---------- vectorspace-module (tier 2, shared declaration, ambient differs) ----------
    {
        "id": "t-vsm-1",
        "pair_id": "vectorspace-module",
        "source_decl": "Module.finrank_self",
        "natural_language": "A ring is a free module of rank 1 over itself.",
        "lean_stmt": """theorem ring_module_self_basis {R : Type*} [Ring R] :
    ∃ (b : Module.Basis (Fin 1) R R), True""",
        "translation_note": "a field is a 1-dimensional vector space over itself became a ring is free of rank 1 over itself — true for rings, tests basis existence at the weaker scalar structure",
    },
    {
        "id": "t-vsm-2",
        "pair_id": "vectorspace-module",
        "source_decl": "Submodule.smul_mem",
        "natural_language": "Submodules are closed under scalar multiplication: if x is in N then r • x is in N for any scalar r.",
        "lean_stmt": """theorem submodule_smul_mem {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (x : M) (hx : x ∈ N) (r : R) :
    r • x ∈ N""",
        "translation_note": "scalar-closure of subspaces became scalar-closure of submodules — verbatim shape since mathlib shares the construction",
    },
    {
        "id": "t-vsm-3",
        "pair_id": "vectorspace-module",
        "source_decl": "Module.Basis.exists",
        "natural_language": "Every finitely generated free module over a ring has a finite basis.",
        "lean_stmt": """theorem free_module_finite_basis {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    ∃ (n : ℕ), Nonempty (Module.Basis (Fin n) R M)""",
        "translation_note": "every vector space has a basis became every FREE module has a basis — the freeness hypothesis is the faithful semantic translation since arbitrary modules need not have bases",
    },
    {
        "id": "t-vsm-4",
        "pair_id": "vectorspace-module",
        "source_decl": "subspace_add_mem",
        "natural_language": "The sum of two submodules is a submodule.",
        "lean_stmt": """theorem submodule_sup_is_submodule {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N P : Submodule R M) :
    ∃ (Q : Submodule R M), ∀ x, x ∈ Q ↔ x ∈ N ⊔ P""",
        "translation_note": "subspace lattice structure became submodule lattice structure — same lattice, weaker scalars",
    },
    {
        "id": "t-vsm-5",
        "pair_id": "vectorspace-module",
        "source_decl": "linear_independent_iff",
        "natural_language": "A family of module elements is linearly independent if and only if every finite linear combination vanishing implies all coefficients vanish.",
        "lean_stmt": """theorem module_linear_independent_iff {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (v : ι → M) :
    LinearIndependent R v ↔ ∀ (s : Finset ι) (c : ι → R), (∑ i ∈ s, c i • v i) = 0 → ∀ i ∈ s, c i = 0""",
        "translation_note": "linear independence definition-translate — the characterization needs no field properties, tests whether definitional content transfers",
    },
    {
        "id": "t-vsm-6",
        "pair_id": "vectorspace-module",
        "source_decl": "Module.Basis.smul_mem_span",
        "natural_language": "The span of a linearly independent family in a free module is a free submodule.",
        "lean_stmt": """theorem span_independent_free {R : Type*} [Ring R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (v : ι → M) (hv : LinearIndependent R v) :
    ∃ (_ : Module.Free R (Submodule.span R (Set.range v))), True""",
        "translation_note": "spans of independent sets — domain hypothesis added because torsion can appear over general rings; the hypothesis-strengthening is documented",
    },

    # ---------- dimension-rank (tier 2, shared declaration, ambient differs) ----------
    {
        "id": "t-dim-1",
        "pair_id": "dimension-rank",
        "source_decl": "Module.finrank_self",
        "natural_language": "The rank of a ring as a module over itself is 1.",
        "lean_stmt": """theorem module_finrank_self_ring {R : Type*} [Ring R] :
    Module.finrank R R = 1""",
        "translation_note": "dim_F(F) = 1 became rank_R(R) = 1 — same declaration, ring instances",
    },
    {
        "id": "t-dim-2",
        "pair_id": "dimension-rank",
        "source_decl": "Module.finrank_mul_finrank",
        "natural_language": "For ring extensions R ⊆ S ⊆ T free and finite as modules, rank_R(T) = rank_S(T) * rank_R(S).",
        "lean_stmt": """theorem tower_law_rings {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Free R S] [Module.Free S T] [Module.Finite R S] [Module.Finite S T] :
    Module.finrank R T = Module.finrank S T * Module.finrank R S""",
        "translation_note": "the tower law — field extensions became ring extensions; freeness hypotheses added because rank multiplication fails without them, exactly the kind of hypothesis semantics transfer testing must expose",
    },
    {
        "id": "t-dim-3",
        "pair_id": "dimension-rank",
        "source_decl": "mk_eq_mk_of_basis",
        "natural_language": "Any two bases of a free module over a commutative ring have the same cardinality.",
        "lean_stmt": """theorem basis_cardinality_invariant_ring {R : Type*} [CommRing R] [Nontrivial R]
    {M : Type*} [AddCommGroup M] [Module R M] {ι ι' : Type*}
    (b : Module.Basis ι R M) (b' : Module.Basis ι' R M) :
    Nonempty (ι ≃ ι')""",
        "translation_note": "invariance of dimension became invariance of rank in equinumerosity form (universe-safe, gate attempt 2) — true for commutative rings (invariant basis number), false for some noncommutative rings, a discriminating prediction",
    },
    {
        "id": "t-dim-4",
        "pair_id": "dimension-rank",
        "source_decl": "rank_nullity",
        "natural_language": "For a linear map between finite free modules over a ring that is surjective, rank of domain equals rank of kernel plus rank of codomain.",
        "lean_stmt": """theorem rank_nullity_rings {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) [Module.Free R (LinearMap.ker f)] :
    Module.finrank R M = Module.finrank R (LinearMap.ker f) + Module.finrank R N""",
        "translation_note": "rank-nullity for free modules with free kernel — the kernel-freeness hypothesis is heavy machinery over rings, documented as the faithful strong form",
    },
    {
        "id": "t-dim-5",
        "pair_id": "dimension-rank",
        "source_decl": "finrank_span_singleton",
        "natural_language": "The span of a single nonzero vector in a torsion-free module has rank 1 if the element is not torsion.",
        "lean_stmt": """theorem rank_span_singleton_ring {R : Type*} [CommRing R] [IsDomain R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    (x : M) (hx : x ≠ 0) :
    Module.finrank R (Submodule.span R {x}) = 1""",
        "translation_note": "span-of-singleton dimension became rank — needs domain + free hypotheses since torsion elements have smaller annihilator structure over rings",
    },

    # ---------- lineartransformation-endomorphism (tier 2) ----------
    {
        "id": "t-lin-1",
        "pair_id": "lineartransformation-endomorphism",
        "source_decl": "Module.End.mul_apply",
        "natural_language": "Endomorphisms of a module form a ring under addition and composition.",
        "lean_stmt": """theorem module_end_ring {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] :
    ∃ (_ : Ring (Module.End R M)), True""",
        "translation_note": "the endomorphism ring exists in both disciplines verbatim — tests instance availability at ring scalars",
    },
    {
        "id": "t-lin-2",
        "pair_id": "lineartransformation-endomorphism",
        "source_decl": "LinearMap.comp_apply",
        "natural_language": "Composition of linear maps between modules is linear.",
        "lean_stmt": """theorem linearcomp_is_linear_ring {R : Type*} [CommRing R] {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    ∃ (h : M →ₗ[R] P), ∀ x, h x = g (f x)""",
        "translation_note": "closure under composition, verbatim shape — tests nothing deep but anchors the pair",
    },
    {
        "id": "t-lin-3",
        "pair_id": "lineartransformation-endomorphism",
        "source_decl": "Module.End.exists_eigenvalue",
        "natural_language": "An endomorphism of a finite free module over an algebraically closed field has an eigenvalue — translated to modules over algebraically closed fields only.",
        "lean_stmt": """theorem eigenvalue_exists_endomorph {F : Type*} [Field F] [IsAlgClosed F]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Finite F M] [Nontrivial M]
    (f : Module.End F M) :
    ∃ (c : F), ∃ (x : M), x ≠ 0 ∧ f x = c • x""",
        "translation_note": "eigenvalue existence — the honest translation keeps field scalars because the statement fails over rings; this tests whether the pair degenerates to vector spaces for eigenvalue content",
    },
    {
        "id": "t-lin-4",
        "pair_id": "lineartransformation-endomorphism",
        "source_decl": "LinearMap.ker_eq_bot_of_injective",
        "natural_language": "A linear map between modules is injective if and only if its kernel is zero.",
        "lean_stmt": """theorem linear_ker_eq_bot_iff_ring {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    LinearMap.ker f = ⊥ ↔ Function.Injective f""",
        "translation_note": "kernel-injectivity correspondence for modules — the additive-group content transfers fully since modules are additive groups",
    },

    # ---------- field-divisionring (tier 2) ----------
    {
        "id": "t-fld-1",
        "pair_id": "field-divisionring",
        "source_decl": "mul_inv_cancel",
        "natural_language": "In a division ring, every nonzero element has a multiplicative inverse with x * x⁻¹ = 1.",
        "lean_stmt": """theorem divisionring_mul_inv {D : Type*} [DivisionRing D] {x : D} (hx : x ≠ 0) :
    x * x⁻¹ = 1""",
        "translation_note": "inverse cancellation direct — division rings keep total inversion so this transfers fully",
    },
    {
        "id": "t-fld-2",
        "pair_id": "field-divisionring",
        "source_decl": "Polynomial.natDegree_prod",
        "natural_language": "Polynomials over a division ring: the degree of a product of nonzero polynomials is the sum of degrees — translated to the noncommutative setting carefully.",
        "lean_stmt": """theorem poly_degree_prod_divisionring {D : Type*} [DivisionRing D]
    (p q : Polynomial D) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree""",
        "translation_note": "degree-of-product — COMMUTATIVITY-FREE in the coefficients since polynomials over rings centralize coefficients by construction; a discriminating case for what commutativity is really needed for",
    },
    {
        "id": "t-fld-3",
        "pair_id": "field-divisionring",
        "source_decl": "finite_field_units_cyclic",
        "natural_language": "A finite division ring has cyclic multiplicative group — Wedderburn says it is a field, so this tests the boundary.",
        "lean_stmt": """theorem finite_divisionring_units_cyclic {D : Type*} [DivisionRing D] [Fintype D] :
    IsCyclic Dˣ""",
        "translation_note": "cyclicity of finite-field units translated to division rings — by Wedderburn's little theorem finite division rings ARE fields so this is deeply true, but the proof content differs completely; a rich retrodiction probe",
    },
    {
        "id": "t-fld-4",
        "pair_id": "field-divisionring",
        "source_decl": "Polynomial.degree_eq_zero",
        "natural_language": "A nonzero polynomial of degree zero over a division ring is a unit of the polynomial ring.",
        "lean_stmt": """theorem poly_degree_zero_isunit {D : Type*} [DivisionRing D]
    {p : Polynomial D} (h : p.natDegree = 0) (hp : p ≠ 0) :
    IsUnit p""",
        "translation_note": "constant nonzero polynomials are units — transfers because units of coefficient division ring lift",
    },
]
