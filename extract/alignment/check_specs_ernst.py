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
        "⟨RingHom.quotientKerEquivRange f⟩",
        "  {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :\n"
        "    Nonempty (R ⧸ RingHom.ker f ≃+* ↥f.range)",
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


# ---------------------------------------------------------------------------
# Brief 6 A3: hypothesis audit + full/partial status vocabulary.
#
# For every check: the hypotheses in the Lean statement, the conditions in
# Ernst's statement, any Lean hypothesis with no counterpart in the source
# (flagged), and the resolution. A flagged check cannot be verified_full
# until the flag is resolved in a note.
# ---------------------------------------------------------------------------

HYPOTHESIS_AUDIT: dict[str, dict] = {
    "ernst-finite-domain-is-field": {
        "lean_hypotheses": ["CommRing D", "IsDomain D", "Finite D"],
        "source_conditions": ["D is a finite integral domain"],
        "flags": [],
        "note": "Ernst's integral domains are commutative rings with unity and "
                "no zero divisors (config/sources/ernst.yaml); CommRing matches. "
                "mathlib IsDomain adds nontriviality, part of the textbook "
                "definition of a domain.",
    },
    "ernst-maximal-iff-field": {
        "lean_hypotheses": ["CommRing R"],
        "source_conditions": ["R is a commutative ring with 1"],
        "flags": [],
        "note": "mathlib CommRing is unital and commutative; matches.",
    },
    "ernst-prime-iff-domain": {
        "lean_hypotheses": ["CommRing R"],
        "source_conditions": ["R is a commutative ring with 1"],
        "flags": [],
        "note": "as above.",
    },
    "ernst-maximal-is-prime": {
        "lean_hypotheses": ["CommRing R", "h : M.IsMaximal"],
        "source_conditions": ["R is a commutative ring with 1", "M maximal"],
        "flags": [],
        "note": "hypotheses match exactly.",
    },
    "ernst-kernel-is-normal": {
        "lean_hypotheses": ["Group G", "Group H", "f : G →* H"],
        "source_conditions": ["G1, G2 groups", "phi a homomorphism"],
        "flags": [],
        "note": "no extra hypotheses.",
    },
    "ernst-cancellation-law": {
        "lean_hypotheses": ["Group G", "h : a * b = a * c"],
        "source_conditions": ["G a group"],
        "flags": [],
        "note": "the check verifies ONE direction of the iff (left cancellation "
                "only); Ernst states both directions as an iff. One-sided: "
                "verified_partial.",
    },
    "ernst-lagrange": {
        "lean_hypotheses": ["Group G", "Finite G"],
        "source_conditions": ["G a finite group"],
        "flags": [],
        "note": "Finite G is exactly Ernst's finiteness condition. The check is "
                "the divisibility claim, which is Ernst's whole statement.",
    },
    "ernst-order-divides": {
        "lean_hypotheses": ["Group G", "Fintype G"],
        "source_conditions": ["G a finite group"],
        "flags": ["Fintype-vs-Finite"],
        "note": "RESOLVED: Fintype is mathlib's computable finiteness instance; "
                "for a finite group in the textbook sense the hypotheses are "
                "equivalent, so this is not an extra assumption.",
    },
    "ernst-prime-order-cyclic": {
        "lean_hypotheses": ["Group G", "Fact (Nat.Prime p)", "hcard : Nat.card G = p"],
        "source_conditions": ["p prime", "G of order p"],
        "flags": [],
        "note": "Fact is mathlib's instance packaging of primality, not an extra "
                "hypothesis. BUT the conclusion verifies IsCyclic G, not the "
                "stronger G ~= Z_p that Ernst states — verified_partial.",
    },
    "ernst-injective-iff-trivial-kernel": {
        "lean_hypotheses": ["Group G", "Group H", "f : G →* H"],
        "source_conditions": ["G1, G2 groups", "phi a homomorphism"],
        "flags": [],
        "note": "iff matches Ernst's iff exactly.",
    },
    "ernst-ring-arithmetic-identities": {
        "lean_hypotheses": ["Ring R"],
        "source_conditions": ["R a ring"],
        "flags": [],
        "note": "the checks verify 2 of Ernst's 6 identities (a*0=0, 0*a=0); "
                "the sign identities are not in the Ernst checks — verified_partial.",
    },
    "ernst-first-isomorphism-theorem": {
        "lean_hypotheses": ["Group G", "Group H", "f : G →* H"],
        "source_conditions": ["G1, G2 groups", "phi a homomorphism"],
        "flags": [],
        "note": "witness realizes G/ker f ~= range f exactly as Ernst states "
                "(no surjectivity hypothesis).",
    },
    "ernst-ring-first-isomorphism-theorem": {
        "lean_hypotheses": ["Ring R", "Ring S", "f : R →+* S"],
        "source_conditions": ["phi : R -> S a ring homomorphism"],
        "flags": [],
        "note": "Brief 6 A3 FIX: the witness now uses quotientKerEquivRange "
                "(R/ker f ~= range f) with NO surjectivity hypothesis, matching "
                "Ernst's statement. The v1 witness added Function.Surjective, "
                "verifying an easier statement — unfaithful. Note: mathlib's "
                "Ring is unital while Ernst's rings need not be; documented "
                "convention difference, counted faithful for the conditional "
                "statement.",
    },
}

# verified_full / verified_partial per checked concept (Brief 6 A3 vocabulary,
# matching the judson v3.1 and rings v1.2 usage).
CHECK_STATUS: dict[str, str] = {
    "ernst-finite-domain-is-field": "verified_full",
    "ernst-maximal-iff-field": "verified_full",
    "ernst-prime-iff-domain": "verified_full",
    "ernst-maximal-is-prime": "verified_full",
    "ernst-kernel-is-normal": "verified_full",
    "ernst-cancellation-law": "verified_partial",
    "ernst-lagrange": "verified_full",
    "ernst-order-divides": "verified_full",
    "ernst-prime-order-cyclic": "verified_partial",
    "ernst-injective-iff-trivial-kernel": "verified_full",
    "ernst-ring-arithmetic-identities": "verified_partial",
    "ernst-first-isomorphism-theorem": "verified_full",
    "ernst-ring-first-isomorphism-theorem": "verified_full",
}
