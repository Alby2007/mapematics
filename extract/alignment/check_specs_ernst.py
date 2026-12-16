"""Hand-authored Lean 4 statements for Ernst result concepts (Brief 5).

Scoped coverage: the ring chapter (the bridge region where the replication
question lives) plus the group isomorphism theorems. Ernst's group basics
realize the same mathlib declarations already verified in the judson runs;
the Lean check is a property of the mathlib statement, not of the book, so
those carry over — documented in findings-5.md.

Same format and faithfulness rules as check_specs_rings.
"""

SPECS: dict[str, list[str]] = {
    # every finite integral domain is a field
    "ernst-finite-domain-is-field": [
        "  (D : Type*) [CommRing D] [IsDomain D] [Finite D] :\n"
        "    IsField D",
    ],

    # maximal ideal iff quotient is a field
    "ernst-maximal-iff-field": [
        "  (R : Type*) [CommRing R] (M : Ideal R) :\n"
        "    M.IsMaximal ↔ IsField (R ⧸ M)",
    ],

    # prime ideal iff quotient is a domain
    "ernst-prime-iff-domain": [
        "  (R : Type*) [CommRing R] (P : Ideal R) :\n"
        "    IsDomain (R ⧸ P) ↔ P.IsPrime",
    ],

    # every maximal ideal is prime
    "ernst-maximal-is-prime": [
        "  (R : Type*) [CommRing R] {M : Ideal R} (h : M.IsMaximal) :\n"
        "    M.IsPrime",
    ],

    # first isomorphism theorem for rings moved to exact witnesses below —
    # the equiv construction is beyond exact? (same as the judson run)

    # group first isomorphism theorem — exact witness below (same as rings)

    # kernels of group homomorphisms are normal subgroups
    "ernst-kernel-is-normal": [
        "  (G H : Type*) [Group G] [Group H] (f : G →* H) :\n"
        "    (MonoidHom.ker f).Normal",
    ],

    # cancellation in a group: ab = ac implies b = c
    "ernst-cancellation-law": [
        "  (G : Type*) [Group G] (a b c : G) (h : a * b = a * c) :\n"
        "    b = c",
    ],

    # Lagrange's theorem: subgroup order divides group order (mathlib's Nat.card shape)
    "ernst-lagrange": [
        "  (G : Type*) [Group G] (H : Subgroup G) [Finite G] :\n"
        "    Nat.card H ∣ Nat.card G",
    ],

    # element order divides group order
    "ernst-order-divides": [
        "  (G : Type*) [Group G] [Fintype G] (g : G) :\n"
        "    orderOf g ∣ Fintype.card G",
    ],

    # prime order groups are cyclic (mathlib's Fact-instance shape)
    "ernst-prime-order-cyclic": [
        "  (G : Type*) [Group G] {p : ℕ} [Fact (Nat.Prime p)]\n"
        "    (hcard : Nat.card G = p) :\n"
        "    IsCyclic G",
    ],

    # injective iff trivial kernel (group homs)
    "ernst-injective-iff-trivial-kernel": [
        "  (G H : Type*) [Group G] [Group H] (f : G →* H) :\n"
        "    Function.Injective f ↔ MonoidHom.ker f = ⊥",
    ],

    # ring arithmetic identities: a·0 = 0 and 0·a = 0 as separate goals —
    # exact? does not split conjunctions
    "ernst-ring-arithmetic-identities": [
        "  (R : Type*) [Ring R] (a : R) :\n"
        "    a * 0 = 0",
        "  (R : Type*) [Ring R] (a : R) :\n"
        "    0 * a = 0",
    ],
}

WITNESSES: dict[str, tuple] = {
    "ernst-ring-first-isomorphism-theorem": (
        "exact",
        "⟨RingHom.quotientKerEquivOfSurjective hf⟩",
        "  {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f) :\n"
        "    Nonempty (R ⧸ RingHom.ker f ≃+* S)",
    ),
    "ernst-first-isomorphism-theorem": (
        "exact",
        "⟨QuotientGroup.quotientKerEquivRange f⟩",
        "  {G H : Type*} [Group G] [Group H] (f : G →* H) :\n"
        "    Nonempty (G ⧸ MonoidHom.ker f ≃* MonoidHom.range f)",
    ),
}

NOT_FORMALISED: dict[str, str] = {
    "ernst-quotient-ring": "construction — R/I is a ring; instance existence verified in the judson ring run for the same realization (Ideal.Quotient.ring)",
    "ernst-correspondence-theorem": "the order-iso formulation needs a lattice statement beyond exact? scope; the judson analogue was verified",
    "ernst-second-isomorphism-theorem": "the correct mathlib shape (quotientInfEquivProdNormalQuotient form) needs comap/quotient nesting that exact? cannot be expected to close; the judson run did not formalise it either",
}

COVERAGE_NOTES: dict[str, dict] = {
    "ernst-ring-arithmetic-identities": {
        "claims": [
            {"claim": "a·0 = 0 and 0·a = 0", "covered_by": "both conjuncts in the check"},
            {"claim": "(-a)b = -(ab) and a(-b) = -(ab)", "covered_by": "not in this check — sign identities verified for the same realizations in the judson run"},
        ],
    },
    "ernst-lagrange": {
        "claims": [
            {"claim": "|H| divides |G| for finite G", "covered_by": "the check"},
            {"claim": "index equals |G|/|H|", "covered_by": "not in this check — index form is a separate mathlib lemma"},
        ],
    },
}
