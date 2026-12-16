"""Ring-theory v1.2 alignment overrides (Brief 5 Part A).

Rule-level fixes driven by the independent review of the ring sample
(review/alignment_sample_ring.claude.md, 15 of 40 wrong):

A1 unity conventions — Judson's rings/subrings/homs do not require a 1;
   mathlib's Ring/Subring/RingHom do. Exact matches are the NonUnital*
   declarations, which exist in the data.
A2 boundary nodes are valid realizations — MvPolynomial, Polynomial.derivative,
   FractionRing.field are in the extraction as boundary nodes and are legitimate.
A3 bundled statements — exact requires every claim realized; otherwise partial.
A4 consistency — euclidean-domain and euclidean-valuation both reformulated;
   trivial-ideals parallels trivial-subgroup.

Same tuple format as the v1 tables: concept_id ->
(label, confidence, [(node_id, role)], justification) — plus an optional 5th
element, a list of convention mismatches (e.g. ["unity"]).
"""

# ---------- definition overrides ----------
DEFS_V12: dict[str, tuple] = {
    # A1: the four core structure definitions move to their NonUnital counterparts
    "ring": ("exact", 0.95, [("NonUnitalRing", "defines")],
             "Judson's rings do not require a multiplicative identity (ring with unity is a separate definition); "
             "the exact mathlib match is NonUnitalRing — Ring additionally bundles a 1"),
    "commutative-ring": ("exact", 0.95, [("NonUnitalCommRing", "defines")],
                         "Judson's commutative ring need not have an identity; NonUnitalCommRing is the exact match, "
                         "CommRing is the narrower unital notion"),
    "subring": ("exact", 0.95, [("NonUnitalSubring", "defines")],
                "mathlib Subring must contain the ring's 1; Judson's subrings need not (his rings need not have one). "
                "NonUnitalSubring is the exact match"),
    "ring-homomorphism": ("exact", 0.95, [("NonUnitalRingHom", "defines")],
                          "Judson's ring homomorphisms need not preserve 1 (phi(1)=1 is a theorem for onto maps, not an axiom); "
                          "NonUnitalRingHom is the exact match"),
    # ring with unity: mathlib Ring does not require 1 != 0, Judson does — strictly broader
    "ring-unity": ("more_general", 0.85, [("Ring", "defines")],
                   "mathlib Ring is a unital ring but does not require 1 != 0 (the zero ring qualifies); "
                   "Judson's ring with unity excludes the zero ring, so mathlib's notion is strictly more general"),
    # A2 review: the quotient ring is the ring structure on the quotient, not the projection map
    "quotient-ring": ("exact", 0.9, [("Ideal.Quotient.ring", "defines")],
                      "the quotient ring R/I is the type Ideal.Quotient with its ring structure; "
                      "Ideal.Quotient.ring is that ring structure instance"),
    # A4 review: parallel to trivial-subgroup (Subgroup.instBot) — the zero ideal is bottom,
    # the whole ring is top in the ideal lattice
    "trivial-ideals": ("reformulated", 0.8, [("Ideal.zero_eq_bot", "characterizes"), ("Ideal.eq_top_iff_one", "characterizes")],
                       "the trivial ideals are the bottom and top of the ideal lattice in mathlib: the zero ideal is ⊥ "
                       "(Ideal.zero_eq_bot) and the unit ideal is ⊤ (Ideal.eq_top_iff_one characterises it). "
                       "the lattice structure plays the definitional role here rather than a named concept"),
    # A4 consistency with euclidean-valuation: same structure, same label
    "euclidean-domain": ("reformulated", 0.85, [("EuclideanDomain", "defines")],
                         "mathlib's EuclideanDomain axiomatises the valuation through an arbitrary well-founded relation and "
                         "drops the monotonicity axiom nu(a) <= nu(ab): a different, more general axiomatisation of the same structure"),
    # review: Judson defines Phi_p for prime p only; mathlib for all n. The irreducibility
    # exercise is covered by cyclotomic.irreducible_rat (also for all n)
    "cyclotomic-polynomial": ("more_general", 0.85, [("Polynomial.cyclotomic", "defines"), ("Polynomial.cyclotomic.irreducible_rat", "characterizes")],
                              "Judson's cyclotomic polynomial is defined for prime indices only; mathlib's Polynomial.cyclotomic is defined "
                              "for every n, and cyclotomic.irreducible_rat proves irreducibility over Q for every n — strictly more general"),
    # A2: MvPolynomial is in the data as a boundary node and is the right realization
    "indeterminates-with-coefficients-in": ("exact", 0.85, [("MvPolynomial", "defines")],
                                            "polynomials in several indeterminates over R are exactly MvPolynomial sigma R "
                                            "(a boundary node in the extraction — boundary realizations are valid)"),
    # A2: Polynomial.derivative is in the data as a boundary node
    "derivative": ("exact", 0.85, [("Polynomial.derivative", "defines")],
                   "the formal derivative of polynomials is Polynomial.derivative, present in the extraction "
                   "as a boundary node — boundary realizations are valid"),
    # A2 rule-level: "out of scope" is never a reason for none when a boundary node exists
    "ring-of-polynomials-in-two-indeterminates-x-and-y-with-coefficients-in": (
        "exact", 0.85, [("MvPolynomial", "defines")],
        "polynomials in two indeterminates are MvPolynomial over a two-element index type — "
        "present as a boundary node, and boundary realizations are valid"),
}

# ---------- result overrides ----------
RESULTS_V12: dict[str, tuple] = {
    # A2: FractionRing.field states the result; the bare FractionRing definition does not
    "field-of-fractions-is-field": ("exact", 0.85, [("FractionRing.field", "characterizes")],
                                    "FractionRing.field is the field instance on the field of fractions — the declaration "
                                    "that states this result (a boundary node in the extraction, valid per the v1.2 rules)"),
    # review: the mathlib lemma is an irreducibility equivalence — a consequence of the descent
    # statement, not the statement itself. No degree-preserving factorization descent statement found.
    "monic-factorization-descent": ("none", 0.6, [],
                                    "no mathlib statement of degree-preserving factorization descent was found: the irreducibility "
                                    "transfer equivalence is a consequence of this lemma but does not state it"),
    # same reasoning applied consistently: the divisibility transfer is used to derive descent
    # but mathlib does not state degree-preserving descent
    "ufd-factorization-descent": ("none", 0.6, [],
                                  "no mathlib statement of degree-preserving factorization descent was found; the divisibility "
                                  "transfer lemma is a consequence used in its place but does not state it"),
    # consistency: same statement family as monic-factorization-descent
    "gauss-lemma-monic": ("none", 0.6, [],
                          "no mathlib statement of monic factorization descent (Z[x] from Q[x], degrees preserved) was found; "
                          "the irreducibility transfer equivalence is a consequence but does not state it"),
    # A3: bundled — the degree addition is realized, 'R[x] is an integral domain' is not
    "polynomial-degree-additive": ("partial", 0.85, [("Polynomial.degree_mul", "characterizes")],
                                   "Polynomial.degree_mul covers the degree-addition claim over NoZeroDivisors base rings; "
                                   "the bundled second claim (R[x] is an integral domain when R is) has no realization in the extraction"),
    # A3: full coverage now — existence (EuclideanDomain instance), uniqueness (div_modByMonic_unique),
    # degree bound (degree_modByMonic_lt)
    "polynomial-division-algorithm": ("exact", 0.85, [("Polynomial.instEuclideanDomain", "characterizes"),
                                                       ("Polynomial.div_modByMonic_unique", "characterizes"),
                                                       ("Polynomial.degree_modByMonic_lt", "characterizes")],
                                      "division with remainder exists by the EuclideanDomain instance on K[x]; div_modByMonic_unique is "
                                      "the uniqueness half; degree_modByMonic_lt is the remainder degree bound"),
    # A3: all three identity groups realized
    "ring-arithmetic-identities": ("exact", 0.9, [("MonoidWithZero.mul_zero", "characterizes"), ("MulZeroClass.zero_mul", "characterizes"),
                                                   ("mul_neg", "characterizes"), ("neg_mul", "characterizes"), ("neg_mul_neg", "characterizes")],
                                   "a0 = 0a = 0 are the MulZeroClass/MonoidWithZero lemmas; a(-b) = -ab and (-a)b = -ab are mul_neg/neg_mul; "
                                   "(-a)(-b) = ab is neg_mul_neg — all in the data"),
    # A3+A1: mostly uncovered and the unity convention cuts both ways
    "ring-homomorphism-properties": ("partial", 0.6, [("NonUnitalRingHom.map_zero'", "characterizes"), ("RingHom.map_one", "characterizes"),
                                                       ("RingHom.map_mul", "characterizes"), ("RingHom.map_add", "characterizes")],
                                     "phi(0) = 0 is NonUnitalRingHom.map_zero' (holds without unity); mathlib's RingHom.map_one proves "
                                     "phi(1) = 1 unconditionally, which is stronger than Judson's onto-only version. The image-of-commutative "
                                     "and image-of-field claims have no realizations in the extraction",
                                     ["unity"]),
    # A2: the bezout linear combination is EuclideanDomain.gcd_eq_gcd_ab, in scope;
    # the uniqueness-of-gcd half has no realization as stated
    "polynomial-gcd-linear-combination": ("partial", 0.7, [("EuclideanDomain.gcd_eq_gcd_ab", "characterizes")],
                                          "EuclideanDomain.gcd_eq_gcd_ab is exactly the Bezout linear combination for Euclidean domains, "
                                          "which includes F[x]; the uniqueness-of-gcd half of Judson's statement has no realization as stated"),
    # review noted the ED->PID link missing from the realization — it is in the data
    "euclidean-is-ufd": ("exact", 0.9, [("EuclideanDomain.instIsPrincipalIdealRing", "characterizes"),
                                         ("PrincipalIdealRing.to_uniqueFactorizationMonoid", "characterizes")],
                         "the full instance chain is in the data: EuclideanDomain.instIsPrincipalIdealRing gives ED -> PID and "
                         "PrincipalIdealRing.to_uniqueFactorizationMonoid gives PID -> UFD"),
    # A1 consistency: the criterion is the closure definition of a non-unital subring
    "subring-criterion": ("reformulated", 0.8, [("NonUnitalSubring", "characterizes")],
                          "definitional in mathlib: the NonUnitalSubring structure is defined by exactly these closure conditions "
                          "(Judson's subrings need not contain 1, matching his ring convention)"),
    # A1: kernels of arbitrary homomorphisms — mathlib's RingHom.ker is for unital homs
    "ring-kernel-is-ideal": ("reformulated", 0.85, [("RingHom.ker", "characterizes")],
                             "definitional in mathlib: RingHom.ker is defined as an ideal of the domain. Convention mismatch: "
                             "mathlib's RingHom preserves 1 while Judson's homomorphisms need not",
                             ["unity"]),
    # no NonUnitalRingEquiv exists in the data: mathlib's RingEquiv is the narrower
    # unital notion, so per the A1 rule this is more_specific with the mismatch recorded
    "ring-isomorphism": ("more_specific", 0.85, [("RingEquiv", "defines")],
                         "mathlib RingEquiv is the bijective unital ring homomorphism; Judson's ring isomorphisms "
                         "need not preserve 1 (his rings need not have one), so mathlib's notion is narrower by convention",
                         ["unity"]),
    # the converse direction (cancellation implies domain) has no realization
    "cancellation-iff-domain": ("partial", 0.75, [("IsDomain.toIsCancelMulZero", "characterizes")],
                                "the forward direction (domains cancel) is the IsCancelMulZero typeclass instance; "
                                "the converse — cancellation implies no zero divisors — has no standalone realization in the extraction"),
    # full coverage upgrades found while authoring v1.2 coverage notes:
    # associates-iff-spans-equal and unit-iff-span-top are both in the data
    "divisibility-ideal-inclusion": ("exact", 0.85, [("Ideal.span_singleton_dvd_span_singleton_iff_dvd", "characterizes"),
                                                      ("Ideal.span_singleton_eq_span_singleton", "characterizes"),
                                                      ("Ideal.span_singleton_eq_top", "characterizes")],
                                     "all three equivalences are in the data: divisibility reversal by span inclusion, "
                                     "associates iff equal spans, and unit iff the span is the whole ring"),
    # found by the v1.2 boundary scan: the ideal correspondence IS in the data as an
    # order-isomorphism construction (equivalence constructions state results).
    # Judson's subring half has no realization -> partial
    "ring-correspondence-theorem": ("partial", 0.75, [("Ideal.relIsoOfSurjective", "characterizes")],
                                     "Ideal.relIsoOfSurjective is the ideal correspondence for quotient maps "
                                     "(ideals of R/I order-isomorphic to ideals of R containing I, as the kernel form); "
                                     "the subring half of Judson's theorem has no realization in the extraction"),
    # found by the v1.2 boundary scan: IsLocalRing is in the data as a boundary node
    "local-ring": ("exact", 0.75, [("IsLocalRing", "defines")],
                   "IsLocalRing is mathlib's local-ring predicate (unique maximal ideal), present in the extraction "
                   "as a boundary node — boundary realizations are valid"),
    # the kernel characterization of the canonical homomorphism is eq_zero_iff_mem
    "ring-canonical-homomorphism": ("exact", 0.85, [("Ideal.Quotient.mk_surjective", "characterizes"),
                                                     ("Ideal.Quotient.eq_zero_iff_mem", "characterizes")],
                                    "Ideal.Quotient.mk is the canonical homomorphism and mk_surjective its surjectivity; "
                                    "eq_zero_iff_mem is the kernel-is-I characterization"),
}
