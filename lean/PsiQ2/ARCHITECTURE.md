# PsiQ2 module architecture

The reusable development is split into four layers. `General` depends only on
mathlib and other `General` modules; `Parametric` depends on `General`; `Q3`
instantiates the parametric layer at `q = 3`; `GeneralQ` is the general-`q`
programme: the sharp bound and equality classification assembled from explicit
numerical inputs, certified in finite ranges. The dependency graph is acyclic.
The Sophie Germain sieve track (`SophieGermain/`, including `LowerBound/`),
the track-independent analytic infrastructure (`Analytic/`) and the audit
tooling (`Audit/`) sit outside these layers and have their own sections below.
The files that existed
before this refactor (`Defs.lean`, `Cyclic.lean`, `Semidirect.lean`,
`Structure.lean`, `Main.lean`, `Assembly.lean`, `Lemma24.lean`, `Thm9.lean`,
`AAI.lean`, `Thm31.lean`, `Extremal.lean`, and `Equality.lean`) are thin
compatibility modules whose only role is to re-export the new implementation
modules under the old import paths.

## General

`General/ElementOrderSums.lean` defines `psi`, `psiC`, and `psiRatio`, and
proves the basic multiplicative and cyclic-group formulae for sums of element
orders. It depends only on mathlib.

`General/CyclicArithmetic.lean` contains the purely arithmetic estimates for
cyclic groups: prime-power and coprime product formulae for `psiC`, lower
bounds, the `R(ℓ,b)` and `u(r,a)` bounds, and the final rational comparisons.
It depends on `ElementOrderSums`.

`General/CoprimeActions.lean` develops the group-theoretic machinery for
coprime actions and fixed-point-free conjugation, including `centralizerIn`,
commuting zpower pairs, and the direct-product recognition lemmas for a
centralising complement. It depends on `ElementOrderSums`.

`General/SylowSmallIndex.lean` proves that a small-index cyclic subgroup leads
to a normal cyclic Sylow subgroup, together with the Schur–Zassenhaus
normal-complement setup used by the assembly. It depends on `CoprimeActions`
and `CyclicArithmetic`.

`General/Statements.lean` collects the statement encodings for the published
inputs used in the proof (`AAIStatement`, `Thm9Statement`, `Thm31Statement`,
`Lemma24Statement`, `PrimeIndexCase3`, and `ResidualQ2Statement`) and two small
first-step consequences. Keeping the encodings separate lets the structural
modules refer to them without importing the assembly. It depends on
`CyclicArithmetic`.

`General/CyclicMaximality.lean` proves the Amiri–Amiri integral inequality in
both strict and non-strict forms, the equality consequence, and the cyclic
maximality input. It depends on `Statements` and `SylowSmallIndex`.

`General/SemidirectIdentities.lean` contains the first-principles
semidirect-product element-order identities, including the HLM Lemma 2.3(6)
identity, the zpower-pair calculations, the centralizer-ratio form of
`psiRatio` for a cyclic prime-power complement, and the proof of HLM Lemma 2.4.
It depends on `Statements` and `CoprimeActions`.

`General/PrimeIndexArithmetic.lean` proves the exact rational computation for
the exceptional case (iii) Sylow subgroup. It depends on
`SemidirectIdentities`.

`General/PrimeIndex.lean` proves HLM Theorem 3.1 and the supporting odd
prime-power classification. It depends on `CyclicMaximality` but not on any
assembly or `q = 3` endpoint.

`General/PrimeIndexCase3Divisor.lean` extracts the arithmetic divisibility
hidden in case (iii) of the prime-index trichotomy: the nontrivial modular
conjugation exponent has a prime-order divisor at least the least prime
divisor of the ambient group order, and that prime divides `r - 1`. It depends
on `PrimeIndex` and modular arithmetic in mathlib.

`General/EqualityTools.lean` contains equality-oriented reusable tools: the
corner-equality form of the final linear arithmetic, absorption of coprime
cyclic direct factors, product-equality transfer, conjugation-action and
semidirect-product decomposition tools, and the parametric uniqueness theorem
for actions of `C_{q²}` on `C_p` with kernel of order `q`. It also houses the
standard finite cyclic model `cyclicZMod n` used by both the extremal
construction and those uniqueness results. It depends on the general
arithmetic and coprime-action layers, but on nothing in `Parametric` or `Q3`.

`General/CyclicPrimeDrop.lean` isolates the arithmetic input used when a
specified prime divides the quotient `s / d`: the cyclic ratio
`psiC d / psiC s` is bounded by the one-step drop at that prime.

`General/NonNormalSylow.lean` develops the coprime primary decomposition of
elements, the transfer machinery behind the Burnside complement in the
non-normal cyclic Sylow case, and the weighted-divisor arithmetic of its
estimate (`psiRatio_le_of_card_sylow_eq_two_mul_add_one`).

`General/NonNormalSylowGeneral.lean` sharpens that estimate by separating
elements which generate a Sylow subgroup from the lower-order elements; the
resulting arithmetic ceiling is `tau q`, the input the v4 framework consumes.

`General/SylowIndexFour.lean` is the scaled form of the Step 1 averaging
estimate for a small-index cyclic subgroup, with numerical coefficient `K`
(instantiated at `4` in the v3 applications).

`General/SylowIndexQ.lean` is Step 1″, the widened form of Step 1′ treating
cyclic subgroups of index below `q r`, used by the v4 hypothesis framework.

The gt-brief-14 modules remove the numerical input on the constant.
`General/CompatibleSylow.lean` gives an invariant Sylow subgroup compatible
with a given one; `General/CubeObstruction.lean` shows that each prime
dividing the centraliser index in the non-normal cyclic Sylow case does so to
exponent at least three; `General/CubeDrop.lean` turns this into the weighted
drop `(q+1)/q⁴`; `General/NonNormalSylowCube.lean` bounds that case by
`tauCube q`; and `General/SylowIndexSharp.lean` gives the cyclic subgroup of
index below `q r` from `z₀(q) = ψ(q)/ψ(q²) < c` alone.

The gt-brief-15 modules in this layer serve the theorem for `qᵏ`.
`General/CyclicDropPow.lean` defines `dropRatio ℓ b = ψ(ℓᵇ⁻¹)/ψ(ℓᵇ)` and
bounds `ψ(d)/ψ(s)` by it, with the equality case, when a prime `ℓ` divides
`s/d` and `ℓᵇ ∣ s`; `General/SylowIndexInvSq.lean` gives the cyclic subgroup of
index below `q r` from the weaker input `1/q² < c`.

The gt-brief-16 modules in this layer are `General/Supersolvable.lean`, which
defines supersolvable groups (the pinned mathlib does not) and imports only
mathlib, and `General/SylowIndexInvSqLe.lean`, which gives the cyclic subgroup
of index below `q r`, or at most `q²` in a `q`-group, from `1/q² ≤ ψ′(G)`.

The gt-brief-17 modules in this layer do not mention the threshold.
`General/OrderBijection.lean` gives, for a solvable group, a bijection to the
cyclic group of the same order that sends each element to one whose order is a
multiple of its own. `General/SmallRankModule.lean` treats faithful irreducible
modules over `𝔽_p` whose rank is below every prime divisor of the group order:
the group is abelian. `General/ChiefFactor.lean` defines
`IsNoncyclicChief φ V p k`, a chief factor presented as a surjection `φ` and a
minimal normal subgroup `V` of its image, proves that a solvable group that is
not supersolvable has one, and bounds element orders by it.
`General/GcdOrderSum.lean` evaluates sums of `gcd (orderOf g, r)`.

`General/HLMArithmetic.lean` is the arithmetic certificate layer of the
Herzog–Longobardi–Maj second-maximal bound (gt-brief-02): the Step-3, Step-4,
Step-9 and Step-11 rational comparisons of [4] Proposition 6 at integer odd
primes, the `hlmF` unpacking, and the monotonicity certificates the descent
consumes. It is purely arithmetic and depends only on the cyclic estimates.

`General/HLMPrimePower.lean` is Step 3 of the same proof: for a non-cyclic
`q`-group (`q` odd) with a cyclic subgroup of index exactly `q`, the coset
count gives `psiRatio G ≤ hlmF q`. It depends on `HLMArithmetic` and
`SylowSmallIndex`.

`General/HLMOddDescent.lean` is the descent assembly and the odd-order
theorem itself: the Step-2 averaging argument, the large-prime descent
through the normal cyclic Sylow subgroup and its cyclic coprime complement,
the strict semidirect ratio estimate of Step 8 with the Step-9/Step-10 ratio
bounds, and the strong induction on the largest prime divisor closing
`thm9StatementOdd_proved : Thm9StatementOdd` — unconditional, standard axioms.
It depends on `HLMPrimePower`, `CyclicMaximality`, `CyclicPrimeDrop` and
`Statements`.

`General/HLMTheoremAArithmetic.lean` is the arithmetic certificate layer of
HLM Theorem A at `q = 3` (gt-brief-03): the `g₃` comparisons (`gq3_at_seven`,
`gq3_antitone`), the prime-power ratio certificates and the `hlmF` bounds the
classification consumes, including `hlmF_le_121_521` covering every
`f`-comparison on the mission-critical path. It is purely arithmetic.

`General/HLMLemma25.lean` is HLM Lemma 2.5 with equality propagation
(`hlm_lemma25`): the quantitative semidirect bound `psiRatio G ≤ hlmGQ q p`
for the Burnside decomposition, with the equality case forcing `|P| = p`.

`General/HLMStructuralGlue.lean` is the structural glue of gt-brief-03:
`burnside_smallest_prime_exact` (the exact-division Burnside decomposition),
`sylow_minFac_nonnormal_forces_coprime_action` (the centralizer has no
3-torsion), and `hlm_modular_deduction` (the modular chain forcing
`3 ∣ p − 1`).

`General/HLMPropositionD.lean` is Proposition D at `q = 3` — the inequality
half of Theorem A part (1): every non-cyclic group of odd order with `3`
exactly dividing its order satisfies `psiRatio ≤ 85/301`, by strong induction
on the cardinality within the exact-division class.

`General/HLMPropositionE.lean` is Proposition E at `q = 3` and the final
theorem: the equality classification `psiRatio = 85/301 ↔
IsPrimePrimeExtremalAt 3 7` in both directions, and
`hlmTheoremAQ3Statement_proved : HlmTheoremAQ3Statement` — unconditional,
standard axioms. It depends on `HLMPropositionD`, `HLMLemma25`,
`HLMStructuralGlue`, `HLMTheoremAArithmetic` and the parametric extremal
assembly of `PrimePrimeClassification`.

`General/HLMCorollary2.lean` is Corollary 2 of the project paper, both halves,
assembled from the three machine-checked inputs (gt-brief-04): `main_sharp`
for the `9 ∣ |H|` branch, `thm9StatementOdd_proved` for `q ≥ 5`, and
`hlmTheoremAQ3Statement_proved` for exact division, closing
`hlmCorollary2Statement_proved : HlmCorollary2Statement` — unconditional,
standard axioms. It depends on `HLMPropositionE` and `Q3/Equality`.

`General/NextPrime.lean` defines `Nat.nextPrime q`, the smallest prime strictly
above `q`, with its three anchoring characterization lemmas (gt-brief-05).

`General/StrongBertrand.lean` proves the strong form of Bertrand's postulate
(gt-brief-05): for `3 < n` there is a prime `p` with `n < p` and
`p + 2 ≤ 2n` — Bertrand's original assertion, excluding `2n − 1` — mirroring
mathlib's central-binomial analysis with the single extra prime factor
absorbed, the same concavity threshold `512`, and an explicit cascading prime
ladder below it; consumed as `nextPrime_add_two_le`.

`General/HLMVariableArithmetic.lean` is the variable-`q` certificate layer
(gt-brief-05): the monotonicity of `hlmF` and of `hlmGQ` in the second
argument, `hlmF_seven`, the Proposition-2.2 polynomial pivot, and
`prop22_chain` — `g_q(p₂) < f(nextPrime q)` at `2q + 1 ≤ p₂`.

`General/HLMStructuralGlueQ.lean` is the structural glue at variable `q`
(gt-brief-05): the complement-normalisation chain, the modular deduction,
and the exact-division quotient inheritance, alongside the frozen `q = 3`
declarations of `HLMStructuralGlue`.

`General/HLMPropositionDQgt3.lean` is Proposition D at `q > 3` — the
inequality half of Theorem A part (2) at variable smallest prime `q ≥ 5`:
`hlm_propD_qgt3` bounds `psiRatio H` by `hlmF (nextPrime q)` within the
exact-division class, architecturally parallel to `HLMPropositionD`, through
the strong-Bertrand-fed averaging chain, the modular-deduction endgame, and
the prime-index branch. It depends on `HLMStructuralGlueQ` and
`HLMVariableArithmetic`.

`General/HLMCorollaryB.lean` assembles the brief's two headline endpoints
(gt-brief-05): `hlmTheoremAQGt3IneqStatement_proved` and
`hlmCorollaryBIneqStatement_proved` — Theorem A part (2) at `q > 3`, the
inequality half, and Corollary B's inequality content (the uniform numerals
`85/301` at `q = 3` and `337/2101` at `q > 3`) — unconditional, standard
axioms. No equality content at `q > 3` is in scope anywhere.

`General/HLM711Arithmetic.lean` is the arithmetic certificate layer of
gt-brief-07 (the `7/11` theorem of arXiv:1610.03669): Lemma 2.1 — the
totient ratio bound `totient_ge_minFac_sub_one_div_maxPrimeFac_mul` — the
strict `psiC`-totient comparison `psiC_gt_card_mul_totient`, the `1/(r+1)`
power-ratio certificates, the `p = 2`/`p = 3` certificates consumed by the
case analysis, and the numerals (`psiC_four`, `psi_klein`, `hlmF_two`).

`General/HLM711Structural.lean` is the structural glue of gt-brief-07: the
parity-free small-index Sylow normality machine
(`sylow_normal_of_index_lt_prime`), the strict packaging of the Lemma 2.2(5)
sum comparison (`psi_lt_prime_power_complement_strict`), and the
Schur–Zassenhaus coprime-complement extraction
(`exists_complement_cyclic_of_quotient_cyclic`).  The ratio
descent/conversion chain that consumes these lives with the inductions, in
`HLM711Theorem3.lean` and `HLM711Theorem1.lean`.

`General/HLM711Theorem3.lean` is Theorem 3 of arXiv:1610.03669:
`hlm711_theorem3` — every non-cyclic finite group, of any order, with
smallest prime divisor `q` satisfies the strict bound `psiRatio < 1/(q−1)`.
No parity hypothesis anywhere: the bound holds at `q = 2` too, where it
degenerates to `psiRatio < 1`; the odd-order specialisation
(`psiRatio < 1/2`) is the remark-level corollary `hlm711_corollary4`,
proved in this module. The proof is strong induction on the cardinality,
the centralizer dichotomy closing through the strict decomposition.
Unconditional, standard axioms.

`General/HLM711Theorem1.lean` is Theorem 1 of arXiv:1610.03669 — the exact
upper bound — plus Proposition 2: `hlm711_theorem1` — every non-cyclic
finite group satisfies `psiRatio ≤ 7/11` — and `hlm711_proposition2`, the
attainment of the bound by the `C_{2k} × C₂` family at odd `k` (attainment
only; no equality classification exists in the source and none is claimed).
The proof is the case analysis on the largest prime divisor `p`: `p = 2`
through the prime-power machinery, `p = 3` through the cyclic-Sylow-3
construction with the direct-product, index-2, and index-3 subcases, and
`p ≥ 5` through the strict quotient descent to the coprime complement,
closing by strong induction on the cardinality. Unconditional, standard
axioms.

`General/Thm9Assembly.lean` is the payoff assembly of gt-brief-07:
`thm9Statement_proved : Thm9Statement` — the unscoped Theorem-9 inequality
of [4] for **all** finite groups, by the `minFac` case split: the even case
rewrites through `hlmF_two` and applies the `7/11` theorem, the odd case is
the frozen `thm9StatementOdd_proved` verbatim. Unconditional, standard
axioms. This discharges the track's last honesty gap — the `q = 2` case of
[4]'s Theorem 9 is machine-checked rather than cited.

## Parametric

`Parametric/Hypotheses.lean` defines the purely numerical hypothesis bundles
`Q2Hypotheses q c` and `Q2HypothesesV2 q c`, together with the
parametric residual-statement encoding, documenting which proof step consumes
each numerical field. The v2 bundle weakens the exceptional case-(iii) input
to the prime-divisor configurations actually produced by the group theory. It
depends on the arithmetic part of `General`.

`Parametric/Bounds.lean` is the parametric assembly layer. It proves the
general prime-index trichotomy case split, the Sylow-complement setup, the
centralising and noncentralising Step 4 cases, and the induction on group
order. Its primary induction is `parametric_bound_v2`; the frozen v1 endpoint
`parametric_bound` is the instance through `Q2Hypotheses.toV2`. Every
remaining numerical input is an explicit field of the corresponding bundle;
no `q = 3` constant is hard-coded in this module. It depends on the
structural `General` modules and on `Parametric/Hypotheses`.

`Parametric/ExtremalConstruction.lean` constructs the general extremal groups
`C_p ⋊ C_{q²}` for primes `q, p` with `q` odd and `q ∣ p - 1`. It proves that
the action kernel has order `q`, that the group is odd, non-nilpotent, in the
`q²` scope, and that its `psiRatio` is exactly
`(1 - u p 1) * (psiC q / psiC (q^2)) + u p 1`. It depends only on `General`
machinery and mathlib.

`Parametric/Classification.lean` is the parametric equality layer. It defines
the purely numerical equality bundles `Q2EqualityHypotheses q p c` and
`Q2EqualityHypothesesV2 q p c`, the cyclic-prime-power extremal shape, and
proves the equality-only assembly:
corner-equality forcing in Step 4b, absorption of a central cyclic Sylow factor
in Step 4a, exclusion of the exceptional prime-index case, and strong induction
on the group order. The primary endpoint is
`cyclicPrimePower_equality_iff_at_v2`; the v1 endpoint
`cyclicPrimePower_equality_iff_at` is its instance through
`Q2EqualityHypotheses.toV2`. Both state that attaining `c` is equivalent, in
the `q²` scope, to being a product of the `(p,q)` configuration and a cyclic
factor coprime to `p q`. It depends on
`Parametric/Bounds`, `Parametric/ExtremalConstruction`, and the equality tools
in `General`.

`Parametric/SophieGermain.lean` discharges the numerical v2 bundles uniformly
for every Sophie Germain prime. It proves the exact cyclic prime-power rational
formulae, the lower bound `r ≥ 2q + 1` in the exceptional case, the universal
Step 1 polynomial inequality, the exceptional case-(iii) estimate, strict
monotonicity of the `u` factor, the general cyclic-divisor drop bound and its
equality case, and assembles `sg_hypotheses` and `sg_equality_hypotheses`. Its
endpoints are `sophieGermain_sharp`, `sophieGermain_attained`, and
`sgBound_three`. It depends on `Parametric/Classification` and the definitions
in `GeneralQ/Main`.

The v3/v4 framework (Briefs 23–28) weakens the numerical inputs further.
`Parametric/HypothesesV4.lean` replaces the index-`4r` Step 1′ input by the
weaker threshold implied by `tau q < c` and bounds the exceptional non-normal
Sylow branch uniformly by `tau q`. `Parametric/BoundsV4.lean` is the index-`qr`
assembly: only the Step 1 call and the exceptional non-normal Sylow estimate
differ from the earlier assembly. `Parametric/ClassificationV3.lean` and
`Parametric/ClassificationV4.lean` are the corresponding equality layers; their
Step 4 equality arguments are unchanged from the v2 layer, the difference being
the trichotomy feeding them, which also treats the exceptional non-normal
Sylow configuration.

The prime-prime half of the extremal classification lives in three modules.
`Parametric/PrimePrimeExtremal.lean` constructs the faithful configurations
`C_p ⋊ C_ℓ` in which a generator of `C_ℓ` acts by an automorphism of order
exactly `ℓ`, with the exact `psiRatio` formula.
`Parametric/PrimePrimeArithmetic.lean` characterises equality in the specified
cyclic prime drops. `Parametric/PrimePrimeClassification.lean` transports the
abstract cyclic-complement structure of Step 4 into the canonical faithful
prime-prime extremal configuration.

The small exceptional cases instantiate the v3 framework:
`Parametric/Q7.lean` at `q = 7`, `p = 29`; `Parametric/Q13.lean` at
`q = 13`, `p = 53`, with the exceptional Step 4b primes `17`, `19` and `23`
treated separately; `Parametric/Q17.lean` at the switched constant
`25945/1096641` (the standard cyclic prime-power configuration is not the
maximiser at `q = 17`), with the equality classification in
`Parametric/Q17Equality.lean`.

## Q3

`Q3/Main.lean` discharges the numerical bundle `q3_hypotheses` at
`q = 3` and `c = 679/2623` from the arithmetic in `General/CyclicArithmetic`,
and proves the frozen theorem `main` as the corresponding instance of
`parametric_bound` without changing its statement.

`Q3/Assembly.lean` contains the frozen `q = 3` compatibility endpoints for the
assembly chain. These endpoints instantiate the general results from
`Parametric/Bounds`; they are retained so that the declarations frozen at
`brief-21` keep both their names and their exact types.

`Q3/Extremal.lean` constructs the order-63 group `C7 ⋊ C9`, proves its order,
non-nilpotence, smallest prime factor, and exact `psiRatio` as the `p = 7`,
`q = 3` instance of `Parametric/ExtremalConstruction`. Its uniqueness
endpoints are thin instances of the parametric uniqueness theorem in
`General/EqualityTools`.

`Q3/Equality.lean` proves the equality characterisation: the frozen theorems
`equality_iff` and `main_sharp`. It discharges `q3_equality_hypotheses` from
the existing `q = 3` arithmetic, uses `Parametric/Classification` as the proof
of the forward direction, and translates the fixed `(7,3)` configuration back
to the frozen `G63` presentation through the uniqueness theorem. The older
frozen supporting declarations remain available with unchanged statements.

`Q3/SophieGermainInstance.lean` rewrites the frozen `main_sharp` endpoint as
`sgBound 3`, making explicit that the original sharp theorem is the first
Sophie Germain case. It depends on `Q3/Equality` and
`Parametric/SophieGermain`.

## GeneralQ

`GeneralQ/Main.lean` is intentionally definitions-only: it records the two
restricted configuration-value formulae `sgConfigValue` and `qConfigValue`,
the scope predicate, and the unproved `GeneralQConjecture` statement. It
depends only on the arithmetic part of `General`. No `General` module may
depend on `GeneralQ`. The programme built on these definitions (Briefs 22–28)
falls into the following groups.

**The conditional theorem and its hypothesis bundles.**
`GeneralQ/SGCondition.lean` isolates the arithmetic input `SGCondition` — the
prime condition behind the general-`q` theorem — and proves the uniform
Step 1 threshold inequality from it; no general proof of the condition is
claimed. `GeneralQ/SGDifficulty.lean` records that a universal proof of
`SGCondition` would also prove the infinitude of Sophie Germain primes.
`GeneralQ/MaximalHypotheses.lean` and `GeneralQ/MaximalHypothesesV4.lean`
discharge all numerical hypotheses of the v3 (resp. v4) parametric framework
from a maximal configuration value, the v4 form needing only the additional
input `tau q < c`. `GeneralQ/Conditional.lean` is the conditional general-`q`
theorem: apart from the explicitly isolated `SGCondition`, the complete sharp
bound and equality classification for `11 ≤ q`.

`Parametric/HypothesesV5.lean` and `GeneralQ/MaximalHypothesesV5.lean` are the
v5 bundle: the numerical input is `z₀(q) < c` with `q ≥ 3`, and both it and
`tauCube q < z₀(q)` are proved, so a maximal configuration value supplies the
whole bundle. `Parametric/BoundsV5.lean`, `Parametric/ClassificationV5.lean`
and `GeneralQ/EqualityV5.lean` are the corresponding bound and equality
layers. `GeneralQ/FrontierV5.lean` assembles `generalQ_sharp`, the sharp
theorem for every odd prime `q` with no hypothesis on `c` beyond being the
maximal configuration value, and `GeneralQ/ConsistencyV5.lean` checks it
against `main_sharp` at `q = 3`. `GeneralQ/ConjectureV5.lean` proves
`GeneralQConjecture q`, the statement recorded in `GeneralQ/Main.lean`, for
every odd prime `q`.

**The theorem for every power of `q` (gt-brief-15).**
`Parametric/PowExtremal.lean` constructs `C_p ⋊ C_{qᵏ}` for `k ≥ 1`, with its
`psiRatio` formula and uniqueness, and `Parametric/PowClassification.lean` has
the two structure theorems for that shape. `GeneralQ/PowConfig.lean` defines
the configuration maximum `IsPowConfigMax q k c`, proves that it exists and
that `tauCube q < 1/q² < c`. `GeneralQ/PowAssembly.lean` is a single induction
proving that a group in scope with `c ≤ ψ′(G)` is extremal, and
`GeneralQ/PowFrontier.lean` deduces `generalQ_sharp_pow`, the sharp bound and
equality classification for every odd prime `q` and `k ≥ 1` with no other
hypothesis on `c`. `GeneralQ/PowConsistency.lean` identifies the maximum at
`k = 2` with that of `generalQ_sharp`. `GeneralQ/PowNilpotency.lean` proves
`HlmCorollary2Statement` from the case `k = 1` and must not import any
`General/HLM*` module, directly or indirectly. Which family attains the
maximum, and ties, are not addressed for `k ≠ 2`.

**Structure and supersolvability for `1/q² ≤ ψ′(G)` (gt-brief-16).**
`GeneralQ/InvSqStep.lean` defines `IsTerminalShape` and proves one step of the
descent: a group that is not a `q`-group has a normal Sylow subgroup for its
largest prime divisor, which is cyclic unless the group has a terminal shape.
`GeneralQ/SupersolvableInvSq.lean` deduces
`isSupersolvable_of_inv_sq_le_psiRatio` directly from that step, and
`GeneralQ/StructureInvSq.lean` deduces `structure_of_inv_sq_le_psiRatio`. Both
are unconditional, and neither module imports the other.

**The supersolvability threshold for odd order (gt-brief-17).**
`GeneralQ/ThresholdVal.lean` defines `thresholdVal`, `IsThresholdPair` and
`IsThresholdMax`, holds the arithmetic, and proves that the maximum exists.
`GeneralQ/ThresholdLargeRank.lean` handles chief factors of rank `k ≥ q`, with
`p = k = 3` separately; `GeneralQ/ThresholdBound.lean` handles `k < q` and
proves the inequality. `GeneralQ/ThresholdEquality.lean` defines
`IsThresholdGroup` and proves `supersolvable_threshold`, with the equality case,
and `isSupersolvable_of_threshold_lt`. `GeneralQ/ThresholdAttained.lean`
constructs groups attaining the bound, and `GeneralQ/ThresholdThree.lean` gives
the explicit value `271/3647` for `q = 3`. Solvability is an explicit hypothesis
throughout, because the odd order theorem is not in the pinned mathlib. No
formula for the maximising pair is claimed.

**The threshold when `2q - 1` is prime (gt-brief-18).**
`GeneralQ/ThresholdTwoMinusOne.lean` is a corollary of `supersolvable_threshold`.
For an odd prime `q` with `2q - 1` prime, the maximising pair is `(2q - 1, q)`
and no other, so the threshold is `thresholdVal (2q - 1) 2 q`
(`isThresholdMax_two_mul_sub_one`), attained only by `(C_{2q-1}² ⋊ C_q) × C_m`
(`supersolvable_threshold_two_mul_sub_one`). It says nothing about other `q`, or
about how many such `q` there are.

**The equality layer.** `GeneralQ/Equality.lean` is the unified equality
classification for general `q`: it routes equality at a maximal configuration
value to whichever of the two configuration shapes is responsible for the
certified cyclic drop, so ties between configurations are handled without
choosing a unique maximiser in advance. `GeneralQ/EqualityV4.lean` is the v4
form; only the widened Step 1″ trichotomy and the `tau` non-normal estimate
differ from the v3 equality proof. `GeneralQ/Explicit.lean` combines the
numerical uniqueness theorem with the group-theoretic equality classification
into explicit extremal shapes under the strict Sophie Germain condition,
including the forced divisibility of the complementary cyclic factor.
`GeneralQ/SmallCases.lean` gives the unified two-shape conclusion in the small
cases `q = 5` and `q = 7` from the previously proved sharp classifications.

**The configuration maximum and the numerical frontier.**
`GeneralQ/ConfigMax.lean` proves that the two explicit families of
configuration values have a largest element.
`GeneralQ/Candidates.lean` indexes the least family-A prime and reduces the
maximum to that candidate or the least shape-B candidate at one of finitely
many smaller progression indices. `GeneralQ/Frontier.lean` separates the
group-theoretic part of the sharp theorem from the single numerical input
`T(q) < c(q)` and proves the exact configuration-level criterion for it, as
shifted polynomial certificates. `GeneralQ/FrontierV4.lean` assembles the v4
sharp theorem, whose only numerical input is `tau q < c` with `c` the maximal
configuration value; `GeneralQ/TauArithmetic.lean` is its arithmetic
certificate machinery, in nested Horner form. `GeneralQ/WitnessArithmetic.lean`
is the second-family witness interface: it machine-checks the strict numerical
comparison for `(C_p ⋊ C_ℓ) × C_{q²}`, consumes a per-prime witness at
`IsConfigMax`, and exposes the uniform large-prime-factor input only through
the explicitly conditional wrapper `generalQ_sharp_of_secondFamilyWitnesses`.

**Transitions and ties.** `GeneralQ/Transition.lean` is the index-two
extremal-family transition, `GeneralQ/TransitionAllK.lean` the transition at
arbitrary index, and `GeneralQ/GeneralIndex.lean` the `j = 1` sufficient
transition for indices two through six — all explicit shifted-polynomial
certificates. `GeneralQ/JOne.lean` proves the strict Sophie Germain condition
and the domination of higher-progression family-B configurations by the
Sophie Germain pair value. `GeneralQ/Ties.lean` records the same-family
non-tie monotonicity; `GeneralQ/TiesV4.lean` the three-adic cross-family tie
constraints (family-A configurations in the congruence class `q ≡ p ≡ 2 mod 3`
cannot tie); `GeneralQ/TiesComplete.lean` the exact fractions, modular
valuations and non-equality results of the Sophie Germain configuration
family. `GeneralQ/Consistency.lean` records the numerical consistency values
the finite-`q` sharp theorems force on the configuration maximum at `q = 13`
and `q = 17`.

**Certificates and the unconditional finite-range theorems.**
`GeneralQ/SGCertificates.lean`, `GeneralQ/SGStrictCertificates.lean` and
`GeneralQ/ICCertificates.lean` are generated finite certificates (by
`scripts/brief25_generate_sg_certificates.py`,
`scripts/brief27_generate_sgstrict_certificates.py` and
`scripts/brief28_generate_ic_certificates.py` respectively), each branch an
explicit witness with `norm_num` arithmetic side goals.
`GeneralQ/Unconditional.lean` discharges `SGCondition` by the generated
certificates for primes up to `1000`, an unconditional sharp theorem in that
finite range. `GeneralQ/UnconditionalV4.lean` is the v4 form: the generated
`IC` certificates discharge the numerical hypothesis `tau q < c` for every
prime `5 ≤ q ≤ 10000`, giving `generalQ_sharp_of_le_N` and
`generalQ_sharp_of_le_10000` (see `docs/frontiers_v4.md` for the frontier
status). External computation extends the `IC` check through `q ≤ 10^8`;
whether it holds for every prime `q ≥ 5` is open.

## Fitting

**Fitting length at most two (gt-brief-19). Conditional.** The main theorem,
`metanilpotent_of_psi`, says that `ψ′(G) > 67/301 = ψ′(S₄)` forces a nilpotent
normal subgroup with nilpotent quotient (`Metanilpotent`). It takes the named
hypothesis `Classification`, a list of the element-order spectra of the finite
groups that have a cyclic core-free subgroup of index at most 14 and are not
metanilpotent. That list was computed with GAP and is not proved in Lean.

`Fitting/Metanilpotent.lean` defines `Metanilpotent`, shows that a cyclic normal
subgroup does not change it, and bounds the order sum over a coset of a cyclic
normal `p`-subgroup. `Fitting/PsiFit.lean` extends that bound to every cyclic
normal subgroup, states `Classification` and proves the main theorem.
`Fitting/PermFour.lean` is unconditional: `ψ′(S₄ × C_m) = 67/301` for `m` prime
to 6 (`psi_perm_four_prod`), and `S₄ × C_m` is not metanilpotent
(`not_metanilpotent_perm_four_prod`). `Fitting/PsiFitEquality.lean` shows, again
conditionally on `Classification`, that these are the only groups with
`ψ′(G) = 67/301` that are not metanilpotent
(`mulEquiv_perm_four_prod_of_psi`). Helper lemmas are in the namespace
`PsiQ2.Fitting`.

**The same theorem without the list (gt-brief-20). Unconditional.**
`metanilpotent_of_lt_psi` and `mulEquiv_perm_four_prod_of_le_psi` give the bound
and the equality case with no named hypothesis. They do not prove
`Classification`; they avoid it, following `docs/gt_fitting_length_two.md`. The
two conditional theorems above are frozen and stay as they are.

`Fitting/SolvableCoset.lean` extends the coset bound to every solvable normal
subgroup (`Fitting.sum_fiber_le_of_isSolvable`). `Fitting/CyclicIndex.lean` shows
that a group with a cyclic subgroup of index at most 11 is solvable
(`isSolvable_of_cyclic_index_le_eleven`), by Burnside's transfer theorem.
`Fitting/SmallAction.lean` is the case analysis for irreducible groups of
automorphisms, and `Fitting/SolvableQuotient.lean` uses it to show that a solvable
group with a cyclic subgroup of index at most 14 that is not metanilpotent has `S₄`
as a quotient (`exists_surjective_perm_four`).
`Fitting/PsiFitUnconditional.lean` puts these together.

## Quandle (gt-brief-21)

A size bound for finite connected quandles, in the namespace `PsiQ2.Quandle`.
It is independent of the rest of the development. A connected quandle with more
than one element whose translations each move `s` points has
`|Q| ≤ (s+2)(s+4)/8`, with equality exactly for the transposition quandles of
`S_m` (`m ≥ 3`) and the quandle of 4-cycles of `S_4`
(`connected_quandle_bound`). **Conditional** on `LiebeckSaxlHypothesis`,
`WhistonHypothesis`, `PrimitiveCheckHypothesis` and `SymAltCheckHypothesis`. The
last two are GAP checks, run by `scripts/quandle/c1.g` and `c2.g`; Lean does not
verify them.

`Quandle/Base.lean` holds the definitions, quotients, affine quandles,
transpositions and the fibre inequality. `Quandle/Faithful.lean` and
`Quandle/Socle.lean` give the structure of the inner automorphism group of a
simple connected quandle, and `Quandle/Structure.lean` concludes
`simple_structure`. `Quandle/Defs.lean` states the hypotheses.
`Quandle/Theorem.lean` treats the small and almost simple cases and proves the
theorem, and `Quandle/ClassSize.lean` proves the class-size claim.

## SophieGermain (the sieve track)

The `SophieGermain/` directory is independent of the group-theory layers
above: it is the explicit upper-bound sieve development for Sophie Germain
prime counting, depending only on mathlib.  Its modules fall into the
following roles.

**Sieve setup and local data.**  `Sieve.lean` puts the congruence sieve for
`n(2n+1)` into mathlib's `BoundingSieve`/`SelbergSieve` framework and proves
the exact counting link to Sophie Germain primes.  `Admissibility.lean`
records the local admissibility facts and excluded residue classes.
`CRT.lean` proves the multiplicativity of the root count of `n(2n+1)` modulo
squarefree moduli.  `Remainder.lean` bounds each congruence remainder by the
root count, unconditionally.  `SieveAP.lean` restricts the sieve to one
arithmetic progression.

**Optimal weights.**  `SelbergOptimal.lean` (Apache-2.0, provenance recorded
in `THIRD_PARTY_NOTICES.md`) is the finite reverse-divisor Möbius inversion
for the truncated optimal Lambda-squared weights.
`OptimalBound.lean` instantiates it for the Sophie Germain polynomial sieve,
giving the parametric bound in terms of the finite denominator and error sum.

**Denominator lower bounds.**  `DenominatorBound.lean` and
`DenominatorBounds.lean` prove the elementary harmonic and divisor-sum lower
bounds, the dyadic recurrence, and the clean quadratic bound
`truncatedSelbergDenominator_ge_log_sq_div_four`.  `Hyperbola.lean` is the
weighted odd hyperbola identity behind them.  `DenominatorRefined.lean`
(Brief 39) keeps the exact local factors at 2 and 3, raising the leading
coefficient to `1/3`.  `FamilyBound.lean` and `FamilyClosedForm.lean`
(Brief 42) capture nonsquarefree mass exactly through the stripped family
`2^a 3^b m`, giving the closed form with positive linear coefficient.

**Error-term estimates.**  `SharpenedError.lean` sharpens the divisor-error
input to `y(1 + log y)^5` shape; `SharpenedErrorRefined.lean` (Brief 40)
proves the refined `y·Q₆(log y)` bound valid for every `y ≥ 1`.
`Reciprocals.lean` is finite inverse-square bookkeeping.

**Prime-reciprocal infrastructure.**  `Mertens.lean` is exact Abel summation
for prime reciprocals; `MertensUpper.lean` gives explicit upper bounds.

**Numerical packaging and endpoints.**  `UpperBound.lean` and
`SharperUpperBound.lean` are the first explicit threshold bounds.
`SharperUpperBoundRefined.lean` re-packages the truncated-optimal bound with
the refined remainder.  `ThresholdBounds.lean` is the clean fixed-dyadic-interval
packaging.  `RefinedInterval.lean`, `RefinedInterval40.lean`,
`RefinedInterval41.lean`, `RefinedInterval42.lean` are the fixed-interval
covers of successive briefs; `RefinedTail.lean` and `RefinedTail42.lean` the
large-range tails; `AllX.lean`, `AllX40.lean`, `AllX41.lean`, `AllX42.lean`
the all-range endpoints valid for every `x ≥ 2`.  `SmallRange.lean` and
`SmallRange210.lean` are the elementary mod-30 and mod-210 counting bounds
used below the cover cutover.

**Structural and conditional material.**  `AlmostPrime.lean`,
`RoughCompanion.lean`, `SurvivorStructure.lean`, `SurvivorWidth.lean`, and
`FullIntervalBound.lean` record what surviving the sieve means structurally.
`ConditionalDensity.lean` and `NTConnection.lean` isolate explicitly-named
unproved hypotheses; `Conjecture.lean` states the basic open statements.
`BrunTitchmarsh.lean` and `BrunTitchmarshExplicit.lean` are the separate
one-dimensional arithmetic-progression sieve track.

## SophieGermain/LowerBound (the lower-bound track)

The `SophieGermain/LowerBound/` directory is the lower-bound research
direction built in Briefs 44–48, following the route document
`docs/sg_lower_bound_route.md`.  Its organising discipline: what is proved
here is finite combinatorics and elementary local arithmetic only; the deep
analytic inputs are black-boxed as explicitly named `Prop` hypotheses, never
assumed.  The modules fall into the following roles.

**Brun's pure sieve, exact and unconditional (Brief 45).**
`BrunTruncation.lean` is the finite combinatorial core: Brun's truncation
identities in subset language, with no analytic and no Sophie Germain
content.  `BrunPrimes.lean` is the finite algebra of prime-finset products —
the bridge between subset cardinality and the classical truncation parameter.
`Basic.lean` sets up the sifted-sequence notation of the whole direction.
`BrunSieve.lean` assembles the exact finite sieve algebra for the sequence
`n(2n+1)`, including Brun's truncated lower inequality.  `BrunDistribution.lean`
is the arithmetic-progression distribution law — exact equidistribution of
integers in residue classes, no deep input — and the decomposition of the
truncated divisor sum into a main term and an explicitly bounded remainder.
`BrunMainTerm.lean` compares the truncated main term with the Euler product,
with the Rankin-type tail bound and the explicit lower bound for the product
itself.  `BrunEndpoint.lean` is the parameter assembly and the unconditional
endpoint `sg_brun_lower_bound`: at the explicit sieve level
`z(x) = ⌊exp(log x/(320·log log x))⌋` the survivor count is at least
`c·x·(log log x)^16/(log x)^16`, with the omega corollaries
`sg_brun_omega_corollary` and `sg_brun_omega_unbounded`.  The exponent `16`
is forced by the crude explicit prime-reciprocal input of `MertensUpper.lean`;
see `docs/sg_brun_sieve.md`.

**The exponent-2 refinement (Brief 47).**  `BrunMertensRefined.lean` replaces
the prime-reciprocal input with a self-contained explicit bound
`Σ_{p≤n} 1/p ≤ log log n + C` at leading constant exactly `1`, proved by
elementary algebra alone — no integrals, no little-o machinery; see
`docs/sg_mertens_refinement.md`.  `BrunExpTwo.lean` propagates it through the
unchanged per-prime comparison to the Euler product lower bound
`V(z) ≥ c/(log z)²` — exponent exactly `2`.  `BrunEndpointExpTwo.lean`
substitutes this into the unchanged Brief-45 assembly, giving the classical
Brun rate unconditionally as `sg_brun_lower_bound_exp_two`, with the omega
corollary re-derived as `sg_brun_omega_corollary_exp_two` and
`sg_brun_omega_unbounded_exp_two`.  Brief 45's exponent-16 theorems remain in
place bit-identical; the project carries both endpoints.

**The Chen-type conditional architecture (Briefs 44 and 48).**
`ChenWeight.lean` is Chen's weighting device as pure finite combinatorics:
`chenWeight2_pos_length_le_two` is the combinatorial heart — positive weight
plus the small-factor exclusions force at most two prime factors.  Nothing
analytic enters here.  `LocalDensity.lean` proves the elementary local density
facts: the sieve dimension `κ = 1` for the sequence `2p + 1` over odd primes,
and the admissibility of the literature's shifted pair `{n + 1, 2n + 3}`.
`ConditionalChen.lean` states the black-boxed analytic inputs as the named
hypothesis bundle `ChenWeightedSieveInput` and proves the conditional chain
`exists_prime_almostPrime_two_mul_add_one_of_chenInput` — from the input,
infinitely many primes `p` with `2p + 1` a `P₂` — using only the finite
combinatorics, isolating exactly where the analytic inputs would enter.
`WellFactorable.lean` (Brief 48) is the well-factorable interface in the
shape of the Chen application: faithful definitions and finite rearrangement
algebra only.  The bilinear/type-II estimates, the large sieve,
Siegel–Walfisz, and every distribution estimate are explicitly out of scope —
named as unresolved obligations in `docs/sg_chen_bridge.md`, not hypothesized
away.  The corrective addendum Brief 48a machine-checked the
degenerate-decomposition resolution: at the degenerate split `M = D, N = 1`
the convolution witnesses are pinned, so the pointwise bound `|λ| ≤ 1` and
the support property follow from the primitive definition — the pinning is a
proved theorem and `MSWellFactorable` is a machine-checked equivalence with
`WellFactorable`, its redundancy documented.

**The machine-checked map of the Chen bridge (Brief 48, WS3–WS4).**
`AnalyticObligations.lean` is the catalogue of the analytic inputs the
literature consumes — `Prop` definitions only, no proof attempts — each
stated at the exact granularity the literature uses it, with every
quantifier, parameter restriction, and uniformity explicit.
`ChenDecomposition.lean` is the decomposition algebra: the weighted sum
connected to the explicitly named sieve-type quantities of the literature's
`S = S1 − ½S2 − ½T1 − T2` decomposition by machine-checked identities —
unconditional finite combinatorics, with no correction quantity estimated
there.  `ChenExceptionBound.lean` is the brief's one unconditional theorem:
the squarefull exceptions of the Chen argument — sifted values `2p+1`
divisible by `q²` for a prime `q ∈ [z, y)` — are few by elementary counting
alone, with no prime-distribution input and the precise exceptional set of
the Chen argument preserved.  `ChenSieveOutputChain.lean` is the re-anchored
conditional chain: the transparent sieve-output-level hypotheses
(`ChenSieveOutputInput`, estimates of the sifted counts themselves),
weighted-sum positivity derived from them through the decomposition algebra
rather than hypothesized, and the chaining through the existing combinatorics
to the infinitude conclusion; the machine-checked implication
`chenWeightedSieveInput_of_sieveOutput` shows the transparent hypotheses
refine the old black box, with the converse failure a documented
non-equivalence.  `ChenConsistency.lean` is the parameter compatibility audit
of the hypothesis set — an acceptance test that the jointly assumed
hypotheses are not vacuous, with what cannot be checked elementarily marked
as an explicit open item.  `ChenMap.lean` is the brief's defining deliverable:
a single module collecting every obligation with the dependency structure
itself machine-checked, so that the missing linear-sieve span is visible in
the actual dependencies as the typed named gap `chenL3MissingSpan` — the only
junction through which the distribution-estimate side (L4) can reach the
sieve-output side (L2).

## Analytic (the track-independent harmonic analysis, Brief 50)

The `Analytic/` directory holds the additive large sieve inequality and its
supporting calculus.  It is deliberately outside `SophieGermain/`: nothing in
it mentions primes, Sophie Germain pairs, or the Chen architecture.  The one
connection to the Sophie Germain obligation catalogue is the bridge module
`SophieGermain/LowerBound/LargeSieveBridge.lean`.  Everything here is
unconditional.  The modules, in dependency order:

`CircleExp.lean` is the circle exponential `e(x) = exp(2πix)`: algebra,
periodicity, continuity.  `FareySpacing.lean` proves that distinct Farey
fractions of order `Q` are circularly separated by at least `1/Q²`, including
the wraparound case.  `TrigSum.lean` defines the windowed trigonometric sum
and the integer-centered translated sum, with the centering factorization, the
norm invariance, the periodicity of the translated sum, the exact frequency
deviation bound `⌊N/2⌋`, and termwise differentiation.  `CircleIntegral.lean`
is circle integration: Fourier orthogonality by the fundamental theorem of
calculus, the shift-general Parseval identity and its instances, the
derivative energy `4π² Σ freq² ‖aₙ‖²`, and the frequency-energy bound.
`MidpointSobolev.lean` is the one-variable midpoint Sobolev inequality with
constants exactly `1/δ` and `1/2`, by tent-weight integration by parts.
`GallagherChain.lean` specializes it to `‖U‖²`, proves integral
Cauchy–Schwarz by a discriminant argument, and assembles the cross-term bound
`∫₀¹ ‖U‖‖U'‖ ≤ 2π⌊N/2⌋ Σ‖aₙ‖²`.  `ArcSum.lean` is the circle comparison: arcs
reduced to starts in `[0, 1)` by an explicit period shift, gap telescoping, and
the bound `Σ arcs ≤ ∫₀¹` for nonnegative continuous periodic integrands.
`LargeSieve.lean` assembles `large_sieve_inequality` (constant
`Q² + 2π⌊N/2⌋`) and `large_sieve_inequality_uniform` (constant `πN + Q²`).

The bridge `LargeSieveBridge.lean` states the amended obligation
`largeSieveUniform_obligation`, proves it (`largeSieveUniform_holds`), and
proves that the canonical `largeSieve_obligation` implies it.  The canonical
obligation is unchanged and still unproved.

`CharacterObligations.lean` (Brief 51) is the character-form interface
register: five `Prop` obligations — the character large sieve in the
audit-fixed shape, the additive-to-character transfer as an explicit
implication, the composite-modulus Gauss-sum norm interface, the
conductor-reorganization identity, and the bilinear distribution estimate in
Harper's Proposition-7.4 shape.  Statements only; nothing in the file is
proved, and none of it is a distribution estimate.

`CharacterTransfer.lean` (Brief 52) turns the first two of those obligations
into theorems: the primitive expansion and Gauss-norm algebra, character
orthogonality over units, enlargement to all characters, the per-modulus
inequality, and the assembly into `characterLargeSieve_holds` (uniform form
`πN + Q²`, primary form `Q² + 2π⌊N/2⌋` alongside) plus
`additiveToCharacterTransfer_holds` with the additive hypothesis abstract.
`ConductorReorganization.lean` (Brief 52) proves the conductor-split
double-sum identity by induction on the modulus bound, using mathlib's
conductor machinery; consumed by later briefs, not by the transfer.  All of it
is exact finite algebra about finite character sums; nothing distributional.

`CoprimeReduction.lean` (Brief 53) machine-checks the coprime reduction of the
variance large sieve end to end: the variance identity in exact classical form
(`variance_identity_coprime_classes` — the φ(q)-weighted sum over coprime
classes of squared deviations equals the non-principal character sum), the
Möbius coprimality detector, the imprimitive expansion of induced character
sums (`characterSum_changeLevel_expansion`), and the per-character
divisor-weight inequality.  The coprime large sieve itself is not here — the
arithmetic inputs (divisor sums) are the documented fracture point; nothing
distributional, nothing about primes in progressions.

`DivisorArithmetic.lean` (Brief 54) machine-checks the divisor-arithmetic inputs
of the coprime large sieve — every row of the Brief-54 consumption table at exact
strength: the telescoping and harmonic comparisons, the divisor expansion of
`r/φ(r)` as a squarefree-divisor sum, the exact divisor-multiple swaps, the
Euler-product domination, `Σ r/φ(r) ≤ eR` (L1), `Σ 1/φ(r) ≤ e(1+log R)` (L2),
τ-submultiplicativity (L7), `Σ τ(m)² ≤ N(1+log N)⁴` (L4), the exact dyadic
series closed form (L5), and `Σ τ(m)/φ(m) ≤ e(1+log X)³` (L6). Standalone
elementary divisor-sum manipulation; no analytic input.
`CoprimeVarianceObligation.lean` (Brief 56) registers the re-fixed coprime
variance large sieve target as a compile-only `Prop` obligation — Harper's
Theorem 7.2 part 1 verbatim, `q`-weighted, explicit constant 1, bracket
`Q·(Q+N)`. **No proof, no analytic content** — statement only, alongside the
frozen register. The Brief-56 extraction (`docs/sg_character_large_sieve.md`
§13) established that the statement is elementary (per-class Cauchy–Schwarz,
no sieve input), that the Brief-55 `φ`-weighted fixing was compilability-driven
and strictly weaker than the literature, and that the Brief-53/54 character
machinery is orphaned for this target.
`CoprimeVarianceProof.lean` (Brief 57) discharges the frozen
`coprimeVarianceLargeSieve_obligation` exactly as written:
`coprimeVarianceLargeSieve_holds` — the `q`-weighted coprime-class variance
of an arbitrary complex coefficient sequence is at most `Q·(Q+N)` times the
squared mass, constant exactly 1 (sharper form `NQ + Q(Q+1)/2`). The proof is
**elementary** in the strict sense — finite counting Cauchy–Schwarz per
residue class at the exact count `N/q + 1` (block induction, no division
algebra), the coprime-class partition of the window, the exact variance
expansion, finite summation; no characters, no sieve machinery, no
coprimality detection anywhere in it. It is not a distribution estimate,
nothing about primes in arithmetic progressions.

`KFrameInterface.lean` (Brief 60) is the typed K-frame interface — a
compile-only contract, no proofs: the prime-convolved weight class, the
26.6 type-II formalization target `typeIICharacterSum_obligation` as a
frozen `Prop`, and the restriction-aware small-conductor analytic
obligation, with the dependency map of `docs/sg_character_large_sieve.md`
§16.  Nothing in the file is proved; the obligations are statements only.

`Perron.lean` (Brief 61, under `Analytic/`) is the truncated Perron lemma
machine-checked in full: `perron_lemma` — for `0 < y`, `y ≠ 1`, `0 < α`,
`1 ≤ T`, the mean `perronMean y α T` differs from the `y < 1` indicator by
at most `2·exp(−α log y)/max(1, T|log y|)` — with `perronMean_one_sub_half`
covering `y = 1`.  The proof is rectangle contour deformation with the
removable singularity peeled off as its own construction, the horizontal
and vertical boundary estimates segment by segment, and arctan elementary
calculus; no prime content, unconditional.

Brief 84 adds three files under `Analytic/`, all unconditional and without
prime content. `PerronDirichlet.lean` proves `perronDirichlet`, Perron's
formula for Dirichlet series (Koukoulopoulos' Theorem 7.2), from
`perron_lemma`: the interchange of sum and integral, the pointwise bound, and
the three-region error sum (the `pd`-prefixed lemmas). `RectangleResidue.lean`
defines `rectBoundary` (mathlib's boundary expression) and `principalPart`,
and proves the simple-pole value `2πi`, the vanishing for poles of order
`j ⩾ 2`, the residue lemma `rectBoundary_residue`, the shift form
`rectBoundary_shift`, and the consistency check
`perron_boundary_inv_of_rectBoundary`. `PerronPsiChi.lean` proves
`perronPsiChi`, the case `f = χΛ` against `−L′/L`; it imports
`Mathlib.NumberTheory.LSeries.Dirichlet`. `Audit/ObligationAuditBrief84.lean`
lists the seven headlines for the obligation audit.

Brief 85 adds two more, again unconditional. `LFunctionBounds.lean` proves the
character-sum bound `charSum_norm_le`, defines the discrete Abel form `Lps`
and proves it differentiable on `Re s > 0` and equal to mathlib's `LFunction`
there (`LFunction_eq_Lps`, uniqueness of analytic continuation), then the
uniform bounds `LFunction_norm_le_nonprincipal`,
`sub_one_mul_riemannZeta_norm_le` (through the regularised series `zetaReg`)
and `sub_one_mul_LFunction_one_norm_le`. `LFunctionRightHalf.lean` covers
`Re s > 1`: `LFunction_norm_le_right`, `LFunction_norm_ge_right`,
`logDeriv_LFunction_norm_le`, `vmSum_eq` and `vmSum_le_pole`.
`Audit/ObligationAuditBrief85.lean` lists the twelve headlines.

Brief 86 adds two more, unconditional. `LandauLemma.lean` is pure complex
analysis: `borelCaratheodory_deriv` (mathlib's `borelCaratheodory_zero` plus
Cauchy's estimate), `landau_divide` (dividing out the zeros in a disc through
`MeromorphicOn.extract_zeros_poles`), `landau_lemma` and `landau_zero_count`.
`LFunctionZeros.lean` defines `lzeroFn χ` (`L(s, χ)`, or `LFunctionTrivChar₁`
for `χ = 1`), proves it has the zeros of `L(s, χ)`, and applies Landau:
`lzero_count` (B3), `lzero_logDeriv` (B4), `lzero_logDeriv_tenth` and
`lemma12_2` (B5). `Audit/ObligationAuditBrief86.lean` lists the seven
headlines.

Brief 87 adds `ZeroFreeRegion.lean`, unconditional. It proves the positivity
inequalities on `Re s > 1` (`three_four_one`, `pair_inequality`,
`pair_inequality_lift`, `pair_inequality_one`), `principal_bound` and
`lift_logDeriv_bound`; then, from `lemma12_2`, the cases of the proof of
Theorem 12.3 (`zf_case_341`, `zf_shape_*`, `zf_case_pair`,
`zf_case_two_real`), `zeta_zeroFreeRegion`, `principal_zeroFreeRegion`,
`theorem12_3` and `exceptionalZero_option` (with `InZeroRegion` and
`ExceptionalData`), and `landau_theorem12_5` and `page_corollary12_7`.
`Audit/ObligationAuditBrief87.lean` lists the twelve headlines.

Brief 88 adds `PerronShift.lean`, unconditional. It transfers Perron's formula for
`ψ(x, χ)` to `LFunction` (`perronPsiChi_LFunction`), fixes the exceptional data for every
modulus (`exData`, `exData_spec`, `IsExc`, `exEps`, `exBeta`), and proves orthogonality for
`ψ(x; q, a)` (`psiChi`, `psiAP`, `psiAP_orthogonality`); then (B4′) on the rectangle
(`logDeriv_strip_bound`, `logDeriv_rect_bound`); the shift (`sigmaOne`, `poleP`, `shiftG`,
`shiftH` with the singularities filled by `dslope`, `shift_identity_pt`,
`shift_rectBoundary`), the edge bounds (`left_integral_bound`, `horiz_integral_bound`) and
E3 (`psiChi_estimate`, `psiChi_estimate_sqrt`); and E4 (`exChar`, `exChar_inv`,
`theorem12_4`, `log_pow_le_exp_sqrt_log`, `theorem12_4_logPower`).
`Audit/ObligationAuditBrief88.lean` lists the eleven headlines.

Brief 89 adds `Siegel.lean`, unconditional (the constant of Siegel's theorem is ineffective).
WS1: Goldfeld's coefficients `goldF = ζ ∗ χ ∗ χ₁ ∗ χχ₁` (`charAF`, `liftMul` for the product of
the lifts to modulus `q q₁`), `goldF_nonneg`, `LSeries_goldF`. WS2: `sgK0`,
`LFunction_norm_le_log`, `LFunction_one_norm_le_log`, `deriv_LFunction_norm_le_log`,
`LFunction_one_norm_le_of_zero`, `LFunction_one_norm_le_of_zero_crude`, `goldFL`,
`goldFL_norm_le`, `LFunction_real_im_eq_zero`. WS3: the weight `rieszW`, its transform `phi5`
(`mellin_rieszW`, `rieszMellin`), `goldIntegrand`, `goldSum`, `goldSum_eq_integral`, the
filled function (`goldP`, `goldQ := dslope goldP 0`, `goldH`), `goldIntegrand_rectBoundary`,
`goldIntegrand_shift`, the edge bounds, `goldSum_ge` and `goldfeld_inequality`. WS4:
`LFunction_changeLevel_eq_zero_iff`, `LFunction_eq_zero_of_liftMul_eq_one`, `goldfeld_lower`,
`zero_gap_of_lower`, `sgNearZero`, `siegel_case_none`, `sg_zero_gap_exists`,
`siegel_case_exceptional`, `siegel_theorem12_10`, `siegel_theorem12_9`, `siegel_exData`.
WS5: `sg_rpow_le_exp`, `exceptional_term_le`, `siegelWalfisz_psi`.
`Audit/ObligationAuditBrief89.lean` lists the fourteen headlines.

Brief 90 adds `SiegelWalfiszPi.lean`, unconditional (ineffective through Siegel's theorem).
WS1: `psiAP_natCast`, `psiAP_prime_part`, `chebyshev_psi_sub_theta_eq`,
`psiAP_sub_thetaAP_bounds`, `sqrt_mul_log_le_exp`, `siegelWalfisz_theta`. WS2: `invLogStep`
(`w_n`), `invLogStep_nonneg`, `sum_invLogStep`, `sum_invLogStep_le`, `primeCountAP_eq_inv_abel`,
`liMain`, `inv_log_intervalIntegrable`, `logIntegral_succ_sub_bounds`,
`liMain_sub_logIntegral_bounds`, `thetaAP_bounds`, `primeCountAP_sub_li_eq`,
`abs_thetaAP_sub_le`, `primeCountAP_sub_li_le`. WS3: `sw_error_absorb`, `siegelWalfisz_proved`
(the frozen `siegelWalfisz_obligation`), `exists_prime_almostPrime_two_mul_add_one`,
`infinite_prime_almostPrime_two_mul_add_one`. `Audit/ObligationAuditBrief90.lean` lists the six
headlines.

Brief 91 (the statement-fidelity audit) adds no mathematics. `Sanity.lean` holds 19
`sanity_*` closed instances, proved by `decide`, `norm_num` or `simp`, that pin what the
definitions mean: `IsAlmostPrime` counts with multiplicity, excludes `0` and admits `1`;
`primeCountAP 100 4 1 = 11`, `primeCountAP 100 4 3 = 13`, `piSG 30 = 6`; the endpoint
predicate at `p = 2, 3, 5, 7, 11` and its failure at `13`; `logIntegral 2 = 0`;
`exData 2 = none`. `Audit/ObligationAuditBrief91.lean` lists them as headlines. Outside
the library, `tools/gen_fidelity.py` writes a scratch Lean file under `tmp/fidelity/`,
prints the statement of every declaration in `docs/fidelity_map.tsv` and every definition
they use, and `check.sh` fails if `docs/FIDELITY_STATEMENTS.md` is stale.

Brief 93 adds `SophieGermain/LowerBound/ChenCount.lean`, unconditional apart from one
conditional form (ineffective through Siegel–Walfisz). It imports the frozen
`ChenDyadic.lean` without editing it, and keeps the quantity that `dyadic_positive`
throws away:
- `dyadicWeighted_ge_quant` gives `K₁·x/(log x)² ⩽ Σ w`, with `K₁ = vConst·2e^γ/400`, under
  the three obligations. `dyadicWeighted_ge_quant_proved` is the same with no premises.
- `chenCount` and `chenCountRough` count the primes in `(X, 2X]` with `Ω(2p + 1) ⩽ 2`; the
  rough count adds the condition that every prime factor of `2p + 1` is `⩾ X^{1/10}`.
- The counting lemma `dyadicWeighted_sub_exc_le` bounds `(Σ w − 2·#exc)/2` above by the
  rough count.
- The headline `chenCount_lower` (no premises) has explicit `K = vConst·2e^γ/1600` and
  ineffective `X₀`.
- The corollaries are `chenCount_lower_plain`, `chenCountUpTo_lower` (cumulative) and
  `exists_prime_almostPrime_two_mul_add_one_of_chenCount` (the Brief 90 endpoint,
  re-derived).
- `SanityChen.lean` pins `chenCount 10 = chenCountRough 10 = 3`.
- `Audit/ObligationAuditBrief93.lean` lists the new headlines.

Brief 94 adds `SophieGermain/LowerBound/ChenCountExponent.lean`, unconditional apart from
its conditional forms. It imports the frozen `ChenCount.lean` without editing it. It raises
the size condition from `X^{1/10}` to `X^{51/500}` by subtraction:
- `smallFactorSet` collects the support primes with a prime factor of `2p + 1` in
  `[x^{1/10}, x^{51/500})`. `card_smallFactorSet_upper` bounds it on the first six pieces
  of `ChenSmallTerm` at `J = 697`, with `sieveF0_le_third`.
- `dyadicWeighted_ge_XV` is the positivity in the units `X₁V₁·2e^γ`.
- `dyadicWeighted_sub_le_exp` is the counting lemma.
- `chenCountExp_lower` (no premises) has `K = vConst·2e^γ/3200` and an ineffective `X₀`.
- `SanityChenExp.lean` pins `chenCountExp 10 = 3`.
- `Audit/ObligationAuditBrief94.lean` lists the new headlines.

Brief 95 adds `SophieGermain/LowerBound/ChenCountExponent2.lean`, unconditional apart from
its conditional forms. It imports the frozen `ChenCountExponent.lean` without editing it,
and takes the subtraction route to `X^{103/1000}`:
- `smallFactorSet2` is bounded on nine `J = 697` pieces, with the per-piece bound
  `log_ratio_697_le_inv` (`1/(300 + i)`). `nine_piece_cost_le` is the exact rational check.
- `dyadicWeighted_ge_XV2` is the positivity with the smaller `η` budget.
- `chenCountExp2_lower` (no premises) has `K = vConst·2e^γ/80000`.
- `SanityChenExp2.lean` pins `chenCountExp2 10 = 3`.
- `Audit/ObligationAuditBrief95.lean` lists the new headlines.

Brief 97 adds two unconditional files. Neither edits a frozen file.
- `SophieGermain/LowerBound/ChenMarginGeneral.lean` defines `chenMarginGen α β ε`, Chen's
  margin for general exponents:
  - `chenMarginGen_tenth` reduces it to `ChenMargin.chenMargin` at `α = 1/10`,
    `β = 1/3 − ε`;
  - `switched_coeff_eq` is the switched coefficient `6α·F₀(6θ) = α/θ`;
  - `chenDelta1Gen_eq` and `chenDelta2Gen_eq` are the single-integral densities.
- `SophieGermain/LowerBound/ChenMargin8.lean` proves
  `chenMargin8_ge : 1/200 ⩽ chenMarginGen (1/8) (3/10) (1/1000)`:
  - the `S₂` integral in closed form;
  - `δ₁` and `δ₂` by 40- and 10-step tables with rational `log` bounds.
- `Audit/ObligationAuditBrief97.lean` lists the new headlines.

Brief 98 adds three files for the sieve side at general exponents. None edits a frozen
file, and each reuses the frozen instance data (`seqA`, `gInst`, `msLogWeightSum`).
- `SophieGermain/LowerBound/ChenParamsGen.lean` (unconditional):
  - `zGen`, `yGen`, `zChenGen` and `P1Gen`, with `rfl` anchors to `zN`, `yN`, `zChen`
    and `P1`;
  - `ChenAdmissible`, with instances at `(1/8, 3/10)` and `(1/10, 997/3000)`.
- `SophieGermain/LowerBound/ChenMainTermsGen.lean`:
  - `S1Gen` and `chenMainGen_lower`, conditional on the linear sieve and Siegel–Walfisz;
  - the `1/8` instance, the `_proved` forms, and `chenMainGen_tenth`.
- `SophieGermain/LowerBound/ChenSmallTermGen.lean`:
  - `S2Gen`, the mesh on `[α, β]`, and `chenSmallGen_upper`;
  - `chenMainSmallGen_combined`, with instances, `_proved` forms and `_tenth` checks;
  - `two_chenMarginGen_eq` and `bracket8_ge`.
- `Audit/ObligationAuditBrief98.lean` lists the new headlines.

Brief 99 adds five files for the switched side at general exponents. None edits a frozen
file; each reuses the frozen parameter-free lemmas.
- `SophieGermain/LowerBound/SwitchedDistributionGen.lean`: `switchedTriplesGen` and the
  weights built on it, with `rfl` anchors, and `switchedDistributionGen_obligation`.
- `SophieGermain/LowerBound/SwitchedMassGen.lean` (conditional on Siegel–Walfisz):
  `tripleSetGen`, the box bound, `gridSumCol` and the per-column grid theorem
  `switchedWGen_le_gridCol`, with the frozen `switchedW_le_grid` rederived.
- `SophieGermain/LowerBound/SwitchedGrid8.lean`: the `1/400` grids at `(1/8, 3/10)`,
  84 column tables, the covers, `switchedMass8_le` and `chenMarginD8_ge` (unconditional).
- `SophieGermain/LowerBound/SwitchedBVGen.lean`: Brief 76's switched distribution with the
  exponents as parameters (suffix `Gen`), the `1/8` instance and `_proved` forms.
- `SophieGermain/LowerBound/SwitchedSieveGen.lean`: Brief 75's switched sieve on the general
  triples, `V1_ratio_tendsto_gen`, `switched_upper_normalisedGen`, and the `1/8` instance
  (`switchedW8_ge`, `switched_upper8`, `switchedSum8_upper`).
- `Audit/ObligationAuditBrief99.lean` lists the new headlines.

Brief 100 adds three files that assemble Chen's chain at `(1/8, 3/10)`, and one sanity
file. None edits a frozen file.
- `SophieGermain/LowerBound/ChenDyadic8.lean`: `dyadicSupport8`, `dyadicWeighted8`, the
  decomposition `dyadicWeighted8_ge`, `NS_lt_zGen_mul_yGen_cube8`, `V1_zChenGen_ge`
  (`0 < α ⩽ 1`), and `dyadicWeighted8_ge_quant` (conditional on the linear sieve and
  Siegel–Walfisz) with its `_proved` form.
- `SophieGermain/LowerBound/ChenException8.lean` (unconditional): `dyadicExc8`,
  `card_dyadicExc8_le` and `exc8_small`.
- `SophieGermain/LowerBound/ChenCount8.lean`: the counting lemma, `chenCount8_lower_of`,
  the headline `chenCount8_lower` with the counted set written out,
  `chenCount8_lower_omega`, `chenCount8` with `chenCount8_eq`, the chain
  `chenCount8_chain`, the earlier counts with constant `K₈`, and the Brief 90 endpoint
  re-derived.
- `SanityChen8.lean` pins `chenCount8 10 = 3`.
- `Audit/ObligationAuditBrief100.lean` lists the new headlines.

Brief 102 adds nine files and one sanity file. None edits a frozen file.
- `SophieGermain/LowerBound/ChenAssemblyGen.lean`: the assembly for general `(α, β)` with
  the margin budget as a parameter: `dyadicWeightedGen_ge`, the exceptional set
  `dyadicExcGen` (unconditional), `dyadicWeightedGen_ge_quant`, `chenCountGen_lower_of`
  (conditional on the linear sieve and Siegel–Walfisz; constant `(c/(1/100))·K`), and
  `chenCount8_lower_of_gen`, Brief 100's conditional count re-derived.
- `SophieGermain/LowerBound/ChenNumericsGen.lean` (unconditional): the cover threshold
  `2001/2000`, the closed form of the `S₂` integral, and the `δ₁`, `δ₂` integrands for
  general `β`.
- `SophieGermain/LowerBound/ChenMargin1396.lean`, `ChenMargin8b.lean` (unconditional,
  generated tables): `chenMargin1396_ge` and `chenMargin8b_ge`.
- `SophieGermain/LowerBound/SwitchedGrid1396.lean`, `SwitchedGrid8b.lean`: the density grids
  at resolution `1/400` with per-column `T₂` rows, the covers, the masses (conditional on
  Siegel–Walfisz, with `_proved` forms), and the grid margins `chenMarginD1396_ge`
  (budget `1/100`, doubled) and `chenMarginD8b_ge` (`3/200`).
- `SophieGermain/LowerBound/ChenCount1396.lean`: `chenCount1396_lower_of`, the headline
  `chenCount1396_lower` (factor size `X^{13/96}`, constant `K`), `chenCount1396_lower_omega`
  and `chenCount1396` with `chenCount1396_eq`.
- `SophieGermain/LowerBound/ChenCount8b.lean`: `chenCount8b_lower` (factor size `X^{1/8}`,
  constant `(3/2)·K`), its `_omega` form, the ratio, and `chenCount8_lower_of_8b`.
- `SophieGermain/LowerBound/ChenChain1396.lean`: `chenCount1396_chain`, the earlier counts
  with constant `K`, and the Brief 90 endpoint re-derived.
- `SanityChen1396.lean` pins `chenCount1396 10 = 3`.
- `Audit/ObligationAuditBrief102.lean` lists the new headlines.

Brief 104 adds one file, definitions only, and no theorem. None edits a frozen file.
- `SophieGermain/LowerBound/WellFactorableHyp.lean`: `IwaniecCoeff` (coefficients bounded by 1
  on odd squarefree `m < M` with prime factors below `z`), `bilinearRemainder` (Iwaniec's
  bilinear form in `msRemainder`), the splits `splitM`, `splitN`, and the **open** obligation
  `wellFactorableLevel_obligation θ`, the hypothesis `H` of the `3/11` route (notes §59.3); **refuted as encoded in Brief 112, false for every `θ`** (`wellFactorableLevel_obligation_false`). No
  theorem concludes or assumes it; `scripts/obligation_audit.lean` imports the file so the
  baseline lists it.

Brief 105 adds two files and an audit file, all unconditional. None edits a frozen file.
- `SophieGermain/LowerBound/IwaniecWeights.lean`: Iwaniec's grid `D_n = D^{ε²(1+η)^n}`,
  `η = ε⁹` (`gridPt`, `boxIdx`, covering and disjointness), the boxed Rosser conditions on
  signatures (`sigAdm`), the boxed weights `boxLam`, `boxUpperW`, `boxLowerW` (boxed
  coefficient of the large part times Rosser's weight at level `D^ε` of the small part), the
  comparisons `rosserUpper_le_boxLam`, `boxLam_le_rosserLower`, the sandwich
  (`boxUpper_sandwich`, `boxLower_sandwich`) and the sieve inequalities (`siftedSum_le_box`,
  `siftedSum_ge_box`). Reuses `RosserWeights.lean` (notes §60.1).
- `SophieGermain/LowerBound/IwaniecSplit.lean`: Lemma 1 (`lemma1_list`, `splitPair_spec`), its
  hypothesis from Rosser's conditions (`c2_of_admL`), the count of signatures
  (`card_sigSet_le`, `card_sigSet_lt_exp`), the regrouping (`regroup`), and the boxed remainder
  as a sum of bilinear forms with `IwaniecCoeff` coefficients
  (`boxRemainder_eq_sum_bilinear_gen`; for `{2p + 1}`, `boxedRemainder_eq_sum_bilinear` and
  `boxedRemainderLower_eq_sum_bilinear`). No remainder is bounded (notes §60.2).
- `Audit/ObligationAuditBrief105.lean` lists the new headlines.

Brief 107 adds two files and an audit file, all unconditional. None edits a frozen file.
- `SophieGermain/LowerBound/IwaniecMain.lean`: the pointwise comparison of the boxed coefficient
  with Rosser's weights up to a Rosser-admissibility shell (`Bdry`, `boxLam_upper_le`,
  `boxLam_lower_ge`), the shell mass (`shell_window_sum_le`, `shell_mass_le`), the split of the
  dimension hypothesis at `u = D^{ε²}` (`hdim_small`, `hdim_large`, `Vb_factor`), the small-prime
  bounds (`small_bounds`), the sign trick, the abstract main terms (`boxUpperMain_abstract`,
  `boxLowerMain_abstract`) and the headlines `boxUpperMain_le`, `boxLowerMain_ge`,
  `boxMainError_small` with the explicit error `boxMainErr` (notes §62.1–62.2).
- `SophieGermain/LowerBound/IwaniecSieve.lean`: `iwaniecSieve_upper` and `iwaniecSieve_lower`
  for `{2p + 1}`, combining Brief 105's sieve inequalities and bilinear remainders with the main
  terms; the dimension hypothesis is a premise and no remainder is bounded (notes §62.3).
- `Audit/ObligationAuditBrief107.lean` lists the new headlines.

Brief 108 adds two files and an audit file. None edits a frozen file.
- `SophieGermain/LowerBound/IwaniecInstance.lean` (unconditional): `shiftCoef` and
  `shiftCoef_iwaniecCoeff`, `bilinear_shift`, `remainder_presift`, `presift_remainder_eq`,
  `hdim_large_inst`, `presift_sieve_lower` (the boxed lower sieve for the pre-sifted sequence),
  `boxMainError_small_cap`, `exists_split_exponents`, `eventually_lengths`,
  `presift_remainder_le` and `eventually_rem_small` (notes §63.1–63.2).
- `SophieGermain/LowerBound/ChenMainTermsWF.lean`: `wf_pointwise` (unconditional) and the two
  conditional endpoints `chenMainGenWF_lower`, `chenMain311WF_lower`, which take
  `wellFactorableLevel_obligation` as an explicit premise (**refuted as encoded in Brief 112, so vacuous as stated**; notes §63.3, §67).
- `Audit/ObligationAuditBrief108.lean` lists the new headlines.

Brief 109 adds four files and an audit file. None edits a frozen file.
- `SophieGermain/LowerBound/SwitchedSieveGenL.lean`: `V1_ratio_tendsto_all`,
  `switched_upper_normalisedGenL`, `box_mem_one_genL`, `switchedWGen_one_geL`,
  `switchedTGen_one_upperL`, `switchedSumGenL_upper` and the consistency
  `switchedSumGen_upper_viaL` (notes §64.0).
- `SophieGermain/LowerBound/ChenDiagonal.lean` (unconditional): `S2Gen_diag`,
  `switchedTGen_zero_diag`, `dyadicExcGen_diag`, `dyadicWeightedGen_ge_diag`,
  `NS_lt_zGen_mul_yGen_cube_diag`, `diag_count_le`.
- `SophieGermain/LowerBound/ChenMarginLevel.lean`: `chenMarginGenL`, `chenMarginDiagL` and their
  consistency with `chenMarginGen`.
- `SophieGermain/LowerBound/ChenAssemblyL.lean`: the budget arithmetic
  `dyadicWeightedGen_ge_abstract`, the counts `chenCountGenL_lower_of` and
  `chenCountDiagL_lower_of`, the consistency theorems `chenCountGen_lower_of_viaL` and
  `chenCount8_lower_of_viaL`, and `chenCount311_lower_of_margin` (premises: the open
  `wellFactorableLevel_obligation`, refuted as encoded in Brief 112, and an explicit margin hypothesis).
- `Audit/ObligationAuditBrief109.lean` lists the new headlines.

`TypeII.lean` (Brief 61) is the proof of Koukoulopoulos' Theorem 26.6
machine-checked end to end, following the fixed §15.1 arrangement
literally: support reduction, the half-integer discretization, the
hyperbola rearrangement, the rectangle factorization, the Perron expansion
`mainTerm_eq_integral` (equation 26.12), the mean-square assembly through
the machine-checked character large sieve applied twice per `t`, and the
final assembly with the explicit constant.  The endpoint is
`typeIICharacterSum_holds_QsqrtM`: for sequences supported on `[1, M]` and
`[1, N]`, the primitive-character type-II sum is at most
`150·(√(MN) + Q√M + Q√N + Q²)·log x·‖f‖₂·‖g‖₂` — a general-sequence
inequality, not a distribution estimate, no prime content.  The frozen
`typeIICharacterSum_obligation` is **not** discharged: its bracket misread
the source's vinculum extents; see `docs/sg_character_large_sieve.md` §17.

`ChenDominance.lean` (Brief 49-family infrastructure, entry repaired in
Brief 62) closes the exception-dominance open item: at the witness
`z(x) = ⌊x^{1/10}⌋` the squarefull-exception count is dominated by any
positive multiple of the weighted sum's scale, proved by explicit
pointwise inequality chaining — no asymptotic machinery — with the
threshold extractible in principle from the proof term.

`TypeIIBridge.lean` (Brief 62) is the corrected type-II interface, the
analogue of `LargeSieveBridge.lean`: `typeIICharacterSumCorrected_obligation`
registers Theorem 26.6 at the true bracket `√(MN) + Q√M + Q√N + Q²` (the
frozen `typeIICharacterSum_obligation` misread the source's vinculum
extents and stays bit-identical, superseded);
`typeIICharacterSum_obligation_implies_corrected` machine-checks that the
frozen form is strictly stronger; `typeIICharacterSumCorrected_holds`
discharges the corrected obligation at the explicit constant 150 off
`typeIICharacterSum_holds_QsqrtM` — no new mathematics.  A
general-sequence inequality, not a distribution estimate, no prime
content.

`Vaughan.lean` (Brief 63) is the passage from `Λ` to the sequences the type-II
engine consumes.  `vaughan_identity` is Vaughan's identity (Koukoulopoulos
Lemma 23.1) as exact algebra of finite divisor sums, through a convolution
algebra for `dirichletConvC` built on a bridge to mathlib's
`ArithmeticFunction` ring; `lambdaSharp` is the complement `Λ − Λ♭`.
`lambdaFlat_dyadic_decomposition` cuts `Λ♭·1_{(·,r)=1}` into the convolutions
of `vaughanAlpha` and `vaughanBeta`, with their support and `ℓ²` facts, and
`corollary26_7_holds` applies the engine block by block: the primitive
character sum of the maximal twisted sums of `Λ♭` is at most
`1800·(x + Qx/√U + Qx/√V + Q²√x)·(log x)³`.  Exact algebra and a
general-sequence inequality; not a distribution estimate, and nothing about
the distribution of primes follows.

`TypeI.lean` (Brief 64) is the other half of Vaughan's identity: the short
pieces in arithmetic progressions.  `apDiscrepancy` is the source's
`Δ_f(y; q, a)` (class sum minus coprime mean); the single counting input is the
interleaving inequality `abs_classSum_sub_le`.  `theorem26_2_holds` is the
type-I estimate for `f ∗ log^v` with arbitrary coefficients,
`corollary26_3_holds` bounds the maximal discrepancy of the source's `Λ♯` by
`3·UV·log x`, and the summed forms give (26.7) and (26.9).  Elementary and
unconditional; no prime-distribution content.  It does not discharge
`typeI_obligation`, which is a statement about primes.

`BVAssembly.lean` (Brief 65) assembles Bombieri–Vinogradov for `Λ` from the
two halves.  It splits `Λ = Λ≤U + Λ♯ + Λ♭` (Brief 64 bounds the first two),
expands `Δ_{Λ♭}` in characters, reduces to primitive inducers with the
coprimality restriction `r = q/d` inside the sum, regroups by conductor, and
splits at `L`.  Small conductors use a hypothesis on the windowed maximum;
large conductors use dyadic shells and `corollary26_7_holds_windowed`.
`sum_maxDiscrepancy_mangoldtSeq_le` is the explicit, unconditional
reduction.  `bombieriVinogradov_of_smallConductorInput` is the endpoint,
**conditional** on `smallConductorInput_obligation` alone.  It discharges
none of `wellFactorableBV_obligation`, `typeI_obligation` or the Chen-chain
input.

`SmallConductor.lean` (Brief 66) registers Koukoulopoulos' Corollary 13.4 as
`corollary13_4_obligation` (Möbius sums in progressions, with the printed side
conditions).  It derives the frozen `smallConductorInput_obligation` from it
(`smallConductorInput_of_corollary13_4`): open `Λ♭` with the Möbius variable
innermost, split it by class mod `q`, apply the obligation at each scale, and
sum.  It composes this with Brief 65 into
`bombieriVinogradov_of_corollary13_4`.  It is **conditional** on Corollary
13.4, which is not proved; the small-conductor input is reduced, not
discharged.

`MoebiusProgressions.lean` (Brief 67) registers Koukoulopoulos' Theorem 13.2,
in the case `κ ∈ {0, −1}`, `k = 1`, as `theorem13_2_obligation` (a mean-value
theorem for multiplicative functions).  It proves the frozen
`corollary13_4_obligation` in two halves: the Möbius side
(`corollary13_4_of_theorem13_2_and_primeInput`: the reduction through
`d = (a, q)`, the character expansion, Theorem 13.2 applied to
`1_{(n,dm)=1} μ χ`), and the prime side
(`primeInputForThm13_2_of_siegelWalfisz`: discrete partial summation from
`π(N; q, b)` to `θ(N; q, b)`, Siegel–Walfisz, orthogonality, the primes
dividing `n₀`).  The endpoints are `corollary13_4_of_theorem13_2` and
`bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`, **conditional** on
`theorem13_2_obligation` and `siegelWalfisz_obligation`, neither proved;
Corollary 13.4 is reduced, not discharged. (Superseded by Brief 70:
`theorem13_2_obligation` follows from Siegel–Walfisz, `MoebiusPNT.lean`.)

`MeanValueElementary.lean` (Brief 69) is elementary and unconditional. It
defines `Λ_f` (`lamF`), `τ_f` (`tauF`), `τ_k` (`tauK`) and `r_f` (`remF`) with
the identities of Koukoulopoulos' §14.1. It proves Exercise 14.8 with the
constant linear in `M` (`exercise14_8_linear`, and `exercise14_8_linear_of_le`
for every `k ⩾ 1`) by strong induction for `τ_f` and the transfer through
`f = τ_f ∗ r_f`. It proves the case `κ = 0` of `theorem13_2_obligation`
(`theorem13_2_kappa_zero`), with `theorem13_2_obligation_iff` splitting the
obligation into its cases `κ = 0` and `κ = −1`. The obligation stays open
(Brief 69; Brief 70 reduces it to Siegel–Walfisz).

`MoebiusPNT.lean` (Brief 70) proves `pntLogPowerError` (the Prime Number
Theorem with log-power error for mathlib's `Chebyshev.psi`) from
`siegelWalfisz_obligation`, the Möbius bound `moebius_sum_le_of_pnt` from it
by strong induction, and the case `κ = −1` of `theorem13_2_obligation`
(`theorem13_2_case_neg_one_of_pnt`) through `f = μ ∗ g`, `g = f ∗ 1`, and
Exercise 14.8 at `k = 2`. Its endpoints `theorem13_2_obligation_of_siegelWalfisz`,
`corollary13_4_of_siegelWalfisz` and `bombieriVinogradov_of_siegelWalfisz`
assume `siegelWalfisz_obligation` alone, which is not proved; the
obligations they conclude are reduced, not proved.

`ChenDistribution.lean` (Brief 71) proves Bombieri–Vinogradov for the Chen
sequence (`chenRemainder_sum_le_of_siegelWalfisz`: the absolute remainder sum
of `msRemainder` over odd moduli up to `2x^{1/2−ε}`) from
`siegelWalfisz_obligation`, through Abel summation against the
`Λ`-discrepancy of `MoebiusPNT.lean`, and its divisor-weighted form
(`divisorWeighted_remainder_le_of_siegelWalfisz`). From these it proves the
frozen `wellFactorableBV_obligation`, `typeI_obligation` and
`typeII_obligation` (reduced, not proved), and re-anchors the Chen chain of
`ChenMap.lean` at Siegel–Walfisz
(`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap`, still
assuming `almostPrimeDistribution_obligation`, `nonConcentration_obligation`
and `chenL3MissingSpan`). `Audit/ObligationAuditBrief71.lean` lists its
headlines for the obligation audit.

`NonConcentration.lean` (Brief 72) proves `nonConcentration_obligation`
outright (the registered instance is degenerate) and the Chen chain with three
hypotheses. `MertensTwoSided.lean` proves two-sided Mertens estimates with
explicit constants, the dimension condition for the density `1/(p − 1)`
(`prod_inv_one_sub_le`) and a lower bound for `V` (`prod_one_sub_ge`).
`FundamentalLemma.lean` proves the lower-bound fundamental lemma
(`fundamental_lemma_lower`, GSM 203 Theorem 19.1 at `κ = 1`, `J = 0`,
unconditional), with the support bound `Dset_log_le`. `ChenPositiveCount.lean`
applies it to `2p + 1` with Brief 71's remainder bound:
`chenType_positiveCount_of_siegelWalfisz` and
`exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz`, both assuming
`siegelWalfisz_obligation` only. `Audit/ObligationAuditBrief72.lean` lists the
headlines for the obligation audit.

`ChenMargin.lean` (Brief 73) defines the normalised linear-sieve functions
`sieveF0`, `sieveSmallF0` by their closed forms, the densities `chenDelta1`,
`chenDelta2` of [MS2017] (6.3) and Chen's constant comparison `chenMargin`. It
reduces the densities to single integrals, checks the closed forms against the
delay-differential system, and proves `chenMargin_ge : 1/100 ⩽ chenMargin (1/1000)`
by generated rational enclosures (`Iu_le_tab_*`, `chenG_int_le_tab_*`,
`chenD1_int_le_tab_*`). Unconditional; by itself it does not make Chen's
weighted sum positive. `Audit/ObligationAuditBrief73.lean` lists the headlines
for the obligation audit.

`LinearSieve.lean` (Brief 74, conditional file) registers the linear sieve,
GSM 203 p. 202, as `linearSieve_obligation`: a family-form statement over
`LinearSieveHyp` (Axioms 1–3 at `κ = 1`, level `y^u`) with conclusion
`LinearSieveConcl` (the bounds `f(u)`, `F(u)` of `ChenMargin`). It also
proves the non-vacuity witness `linearSieveHyp_nonvacuous`.
`MertensPowerRange.lean` (unconditional) adds the Mertens lower half,
`primesRange`, and the limit of `V1`. `ChenMainTerms.lean` builds the Chen
instance (`seqA`, `P1`, `S1`) and proves `chenMain_lower`.
`ChenSmallTerm.lean` cuts the `q`-range into power ranges (`Rp`, `seqB`,
`XB`), proves the Riemann sum `riemann_upper`, and proves `chenSmall_upper`
and `chenMainSmall_combined`. Both assume `linearSieve_obligation` and
`siegelWalfisz_obligation`, and neither is a positive Chen-weighted count.
`Audit/ObligationAuditBrief74.lean` lists the headlines for the obligation
audit.

`SwitchedDistribution.lean` (Brief 75, conditional file) defines the switched
weights `switchedA` (triples of `T₁`, `T₂` at `z = ⌈x^{1/10}⌉`,
`y = ⌈x^{997/3000}⌉`, `N = 4x + 3`), their classes `m ≡ 1 (mod 2r)` and the
remainder sum `switchedRemSum`, and registers `switchedDistribution_obligation`.
`SwitchedMass.lean` proves the density bound `switchedMass_le` (explicit
`D₀ = 23/40`, `D₁ = 7/5000`, by generated box sums `grid0_col_*`) and the lower
bound `switchedW_ge`, from Siegel–Walfisz alone. `SwitchedSieve.lean` builds the
switched sequence (`seqB`, sifted by all primes below `x^{1/6}`, density
`deltaSw`), proves `linearSieveHyp_switched`, `switched_upper` and
`switched_upper_normalised`. `ChenDyadic.lean` assembles the dyadic chain:
`chenMarginD_ge` (unconditional), the decomposition `dyadicWeighted_ge`, the
exceptions `card_dyadicExc_le`, `dyadic_positive`, and the endpoint
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve`, assuming
`linearSieve_obligation`, `siegelWalfisz_obligation` and
`switchedDistribution_obligation`. The frozen `p ⩽ x` chain is untouched.
`Audit/ObligationAuditBrief75.lean` lists the headlines for the obligation
audit.

`ConvolutionBV.lean` (Brief 76, unconditional) proves a Bombieri–Vinogradov
bound for window convolutions, `sum_norm_apDiscrepancy_windowConv_le`: for
`windowConv α β Y₁ Y = 1_{[Y₁, Y]}·(α ∗ β)` with `|α|, |β| ⩽ 1` and `α` supported
in `[K₀, K₁]`, it bounds `Σ_{q ⩽ Q} |Δ(c; Y, q, 1)|`. Its pieces: the inner window
sums `betaWindowSum`, the dyadic blocks `fBlock`/`gBlock` with Theorem 24 on each
(`block_typeII_le`), the shells (`shell_le`, `large_le`), the small conductors
(`small_le`, from a hypothesis on `β`), and the per-modulus expansion with the
principal character removed (`norm_apDiscrepancy_one_le`, `primSum`).
`SwitchedBV.lean` (Brief 76, conditional file) proves
`primeCharSum_small_of_siegelWalfisz` (prime character sums at small conductors
from Siegel–Walfisz), the factorisation `switchedA_eq_conv` with
`switchedAlpha`/`switchedBeta` and their supports, the expansion
`switchedRemSum_le`, the instance bounds (`switched_small`, `switched_rhs_le`
and its arithmetic pieces), and the endpoints
`switchedDistribution_of_siegelWalfisz` (assuming `siegelWalfisz_obligation`) and
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`
(assuming `linearSieve_obligation` and `siegelWalfisz_obligation`).
`Audit/ObligationAuditBrief76.lean` lists the headlines for the obligation
audit.

`RosserWeights.lean` (Brief 77, unconditional) is the first stage of the proof
of `linearSieve_obligation` (blueprint §34.2 of `sg_character_large_sieve.md`).
It defines Rosser's weights at `β = 2` on subsets of the sifting set:
`rosserAdm` (admissibility at an offset, with a running-product scale),
`rosserLam`, `rosserLower` (`λ⁻`), `rosserUpper` (`λ⁺`) and the `d`-view
`rosserWeight`. It proves the insertion rule `rosserAdm_insert`, the recursion
`rosserW_succ` and the sign induction `rosserW_sign`, reusing
`FundamentalLemma`'s position bookkeeping. On these rest the sandwich pair
(`rosserLower_sandwich`, `rosserUpper_sandwich`), the size `abs_rosserLam_le`,
the supports (`rosserUpper_support`, `rosserLower_support`, via
`rosserAdm_prod_lt`), the trivial case, and the reduction pair
(`siftedSum_le_rosser`, `siftedSum_ge_rosser`, with `rosserG`, `rosserRem` and
`rosserRem_le_axiom3`). `Audit/ObligationAuditBrief77.lean` lists the headlines
for the obligation audit.

`LinearSieveFn.lean` (Brief 78, unconditional) is the second stage (B1–B6 of
§34.2). It defines `hfn` (`h` of [BJS] (7)), `Hfn` (`H`, as `∫_{s−1}^∞ h`) and
`Etail` (`E₁(3)`), and proves B4 (`hfn_sub_one_le`), B5 (`Hfn_le`) and (26)
(`Hfn_three_le`). The numerical core is `three_Etail_le`:
- `Etail_le_sum` splits the integral, and `piece_le` bounds each piece by a
  degree-8 alternating Taylor polynomial (`taylorInv`);
- the moments are exact (`mom`, `mom_succ`, `momPoly`);
- `Etail_poly_le` is the final polynomial inequality, with `e^{−1}` enclosed by
  `exp_neg_one_mem`.

It then defines the `f_n` (`fn`, with lower limits `cLow`) and proves, by one
induction (`FnGood`, `fnGood`, through the clamped integrand `gClamp` and its
primitive `Jfn`), the support `fn_eq_zero`, nonnegativity, continuity and
antitonicity. On these rest the recursion `fn_recursion` with `∫^∞`, the decay
B6 (`fn_decay`, `fn_le_of_odd`, `fn_le_of_even`, with thresholds `thr`), and the
summability corollaries `fn_summable_and_tsum_le` and
`fn_odd_summable_and_tsum_le`. `Audit/ObligationAuditBrief78.lean` lists the
headlines for the obligation audit.

`LinearSieveFF.lean` (Brief 79, unconditional) is the third stage (C1–C4 of
§34.2). It defines `FF` (`𝔽 = 1 + Σ_{n odd} f_n`), `ff` (`𝕗 = 1 − Σ_{n even} f_n`
on `[2, ∞)`, `0` below) and `Aconst` (`A = 3𝔽(3)`):
- C1: domination by `2κⁿ` (`fn_odd_le_geom`, `fn_even_le_geom`), summability,
  continuity (`FF_continuousOn`, `ff_continuousOn`) and the bounds
  `abs_FF_sub_one_le`, `abs_ff_sub_one_le`;
- C2: `mul_FF_eq_Aconst`, `mul_FF_eq_integral`, `mul_ff_eq_integral`, by
  termwise integration (`hasSum_integral_geom`) of the differences `Jfn_sub`;
- C3: `tendsto_sq_mul_FF_sub_one`, `tendsto_sq_mul_ff_sub_one`;
- C4: `ff_two_eq_zero`, through the clamped `Pc`, its primitive `Phi` and the
  adjoint `Lam` (`Lam_const`, `Lam_three_eq_zero`, `Lam_three_eq`), with the
  corollaries `mul_ff_eq_integral_of_two` and `ff_continuousOn_Ioi`.
`Audit/ObligationAuditBrief79.lean` lists the headlines for the obligation audit.

`LinearSieveConst.lean` (Brief 80, unconditional) is the fourth stage (C5–C6 of
§34.2). It defines `einInt` (the difference slope of `1 − e^{−t}` at `0`), `Ein`,
`phiE` (`φ = e^{−Ein}`) and `qfun` (`q(s) = ∫_{Ioi 0} e^{−sx}φ`), in five
deliverables:
- the improper integrals: `Ein_hasDerivAt`, `integrableOn_qInt`,
  `integrableOn_qDerivInt`, `qfun_hasDerivAt` (under the integral), `qfun_le`,
  `le_qfun`;
- the boundary terms: `qfun_succ_eq` and `mul_deriv_qfun` (by parts on `Ioi 0`,
  with `boundary_zero`, `boundary_atTop`), `tendsto_mul_phiE_qfun_one`, and
  `Ein_sub_log_eq` (by parts on `[δ, x]`, with `boundary_log_zero`);
- Euler's constant: `tendsto_Ein_sub_log`, `qfun_one_eq`;
- `A = 2e^γ`: `Pfn` (`P = 𝔽 + 𝕗`), `mul_Pfn_eq_integral`, the adjoint `Adj` (through
  the clamped `PPc`, `Gsum`, `adjInt`, `Psi`), `Adj_const`, `tendsto_Adj`,
  `Adj_two_eq`, and `Aconst_eq_two_exp_eulerMascheroni`;
- the closed forms: `FF_eq_sieveF0`, `ff_eq_sieveSmallF0`, through
  `mul_sieveF0_eq_integral`, `mul_sieveSmallF0_eq_integral` and the four interval
  steps.
`Audit/ObligationAuditBrief80.lean` lists the headlines for the obligation audit, one
list per deliverable.

`LinearSieveMain.lean` (Brief 81, unconditional) is the fifth stage (D1–D5 of §34.2).
It defines `Vb` (`V(u) = ∏_{p<u}(1 − δ(p))`), the weighted sum `Psi`, `Tn`, `tauSeq`
and `phiFn`:
- D1: `rosserAdm_scale`, `rosserG_insert`, `Psi_insert`, `sum_delta_Vb`,
  `rosserG_eq_sub_Psi`, `rosserG_upper_eq`, `rosserG_lower_eq`;
- D2: `Tn_succ`, `Tn_one`, `Tn_one_eq`, `Tn_one_eq_zero`;
- D3: `partial_summation_claim` (the induction on the number of primes in `[t, z)`),
  `partial_summation_core`, `integral_density`, `integral_J_step`, `partial_summation`;
- D4: `sum_tauSeq_le`, `hfn_antitone`, `integral_phiFn_le`, `range_even`, `range_odd`,
  `Tn_succ_le`, `star_bound`, `caseA_alg`, `caseB_alg`, `Tn_one_le`, `Tn_le`;
- D5: `rosserG_upper_le`, `rosserG_lower_ge`, with `C = 29600`.
`Audit/ObligationAuditBrief81.lean` lists the headlines for the obligation audit, one
list per deliverable.

`LinearSieveProof.lean` (Brief 82, unconditional) is the assembly (Stage E of §34.2):
- E1, removing the small primes: `smallSeq`, `siftedSum_smallSeq`, `siftedSum_anti`,
  `divSum_smallSeq`, `sieveRemainder_smallSeq` (the Axiom 1 identity),
  `sieveV_filter_mul`, `rosserRem_smallSeq_le`;
- E2, the dimension condition: `slack_le`, `hdim_big`, `hdim_of_axiom2`;
- E3–E4, the level and the remainder: `tendsto_levelRatio`, `prod_small_le`,
  `sieveV_inv_le`, `rem_le_of_bounds`, `eventually_rem_le`;
- E3–E5, the cases: `CoreHyp`, `upper_core`, `lower_core`, `upper_core_one`,
  `eventually_upper`, `eventually_upper_one`, `eventually_lower`,
  `eventually_lower_two`;
- in the namespace `PsiQ2`: `linearSieve_proved : linearSieve_obligation` and
  `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` (premise
  `siegelWalfisz_obligation` only).
`Audit/ObligationAuditBrief82.lean` lists the headlines for the obligation audit, one
list per step.

`GaussSumNorm.lean` (Brief 83, unconditional) proves
`gaussSumNormPrimitive_proved : gaussSumNormPrimitive_obligation` in one line from
mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar`; it imports
`Mathlib.NumberTheory.LSeries.Nonvanishing`. `Audit/ObligationAuditBrief83.lean` lists it
for the obligation audit.

## Audit (the obligation audit, Brief 68)

`Audit/ObligationAudit.lean` defines the command `#obligation_audit`. It
imports the whole library, reads the environment, and proves nothing. It
holds the explicit list of headline theorems: the declarations the paper's
formal-verification section names, plus the endpoints of Briefs 61–67. For
each headline theorem it prints:

- the named hypotheses among its premises, and its other propositional
  premises by head symbol;
- its axioms;
- the named hypotheses in its dependency closure, as assumed, proved, or only
  inside another named hypothesis's definition.

For each named hypothesis it prints the theorems that conclude it, and a
status: proved, reduced or open. `scripts/obligation_audit.lean` runs the
command. Its output is committed as `OBLIGATIONS_baseline.txt`, and
`check.sh` fails if the output changes. Regenerate the baseline
deliberately, as `AGENTS.md` says, whenever what a headline theorem assumes
changes.

Brief 68's headline list is pinned by its fingerprint. So
`Audit/ObligationAuditLater.lean` (Brief 69) lists later headline theorems in
`headlineTheoremsLater` and defines `#obligation_audit_all`, the same audit
over both lists. `Audit/ObligationAuditRun.lean` (Brief 70) makes the audit
reusable: `runObligationAudit` takes any list of headlines, Brief 70's are in
`headlineTheoremsBrief70`, and `#obligation_audit_through70` audits all three
lists. Later briefs extend the chain in the same pattern, each adding a
`headlineTheoremsBrief<N>` list and a `#obligation_audit_through<N>` command:
`Audit/ObligationAuditBrief71.lean`, `Audit/ObligationAuditBrief72.lean` and
`Audit/ObligationAuditBrief73.lean` so far.
`scripts/obligation_audit.lean` runs the current command,
`#obligation_audit_through73`.

`Audit/ObligationAuditGt14.lean` (gt-brief-14) lists that brief's headline
theorems and defines `#obligation_audit_gt14`, which
`scripts/obligation_audit.lean` now runs.

`Audit/ObligationAuditGt15.lean` (gt-brief-15) does the same for its headlines
with `#obligation_audit_gt15`, which `scripts/obligation_audit.lean` now runs
in place of the gt-brief-14 command.
`Audit/ObligationAuditGt16.lean` (gt-brief-16) adds its two theorems with
`#obligation_audit_gt16`, which the script now runs instead.
`Audit/ObligationAuditGt17.lean` (gt-brief-17) adds its six theorems with
`#obligation_audit_gt17`, which the script now runs in place of that command.

`Audit/ObligationAuditGt18.lean` (gt-brief-18) adds its three theorems with
`#obligation_audit_gt18`, which the script now runs in place of that command.

`Audit/ObligationAuditGt19.lean` (gt-brief-19) adds its four theorems with
`#obligation_audit_gt19`, which the script now runs in place of that command. Two
of them show `PsiQ2.Classification` as a premise.

`Audit/ObligationAuditGt20.lean` (gt-brief-20) adds its five theorems with
`#obligation_audit_gt20`, which the script now runs in place of that command. None
of them has a premise.

`Audit/ObligationAuditGt21.lean` (gt-brief-21) adds its five theorems with
`#obligation_audit_gt21`, which the script now runs in place of that command.
The three bound theorems show their hypotheses as premises.

Two top-level files sit outside the layered structure. `AxiomAudit.lean` is
the axiom audit `check.sh` runs: a long series of `#print axioms` commands
over the public endpoints, proving nothing. `Blueprint.lean` is the
deliberately unimported blueprint scaffold; it is exempt from the
forbidden-artifact scan and no other module may import it.

Brief 110 adds three files, a sanity file and an audit file. None edits a frozen file.
- `SophieGermain/LowerBound/SwitchedGrid311.lean` (unconditional apart from the proved
  Siegel–Walfisz in `switchedMass311_le`): the `j = 1` density grid at `(3/11, 3/11)`, 25 columns
  and 494 cells, `gridSum311_le` (`⩽ 8484/100000`), the cover `cover311`, `switchedMass311_le`
  and `switchedMass311_le_proved`.
- `SophieGermain/LowerBound/ChenMargin311.lean` (unconditional): `chenMargin311_ge`,
  `1/100 ⩽ chenMarginDiagL (3/11) (579/1000) D₁³¹¹`.
- `SophieGermain/LowerBound/ChenCount311.lean`: `chenCount311_lower_of` and
  `chenCount311_lower_of_omega` (**conditional on `wellFactorableLevel_obligation
  (29/50)`**, which Brief 112 refuted as encoded, so these are vacuous as stated; superseded by `chenCount311_lower_of_wf`), the named count `chenCount311`, and the unconditional chain
  `chenCount311_le_chenCount1396`, `chenCount311_chain`.
- `SanityChen311.lean` pins `chenCount311 10 = 3`.
- `SophieGermain/LowerBound/WellFactorableHypBounded.lean` (Brief 112): `wellFactorableLevel_obligation_false` (the encoded `H` is false for every `θ`) and the corrected `wellFactorableLevelBounded_obligation` (the old body with `ε < θ`; open at `29/50`).
- `SophieGermain/LowerBound/ChenCount311Bounded.lean` (Brief 112): the `3/11` chain re-derived from the corrected hypothesis (`chenMainGenWF_lower_bounded`, `chenMain311WF_lower_bounded`, `chenCount311_lower_of_margin_bounded`, `chenCount311_lower_of_bounded` and `_omega`), **conditional on `wellFactorableLevelBounded_obligation (29/50)`**; the old chain is untouched.
- `SophieGermain/LowerBound/WellFactorableHalf.lean` (Brief 112): `wellFactorableLevelBounded_of_le_half`, the corrected hypothesis at every `θ ≤ 1/2` with no other assumption (a satisfiability witness; nothing at `29/50`).
- `Audit/ObligationAuditBrief112.lean` lists the new headlines.
- `SophieGermain/LowerBound/WellFactorableWeights.lean` (Brief 113): `wellFactorableWeights_obligation` (`H₂`, the hypothesis for well-factorable weights; open at `29/50`), `wellFactorableWeights_of_bounded` (`H₁ ⇒ H₂`) and `wellFactorableWeights_of_le_half` (a satisfiability witness at `θ ≤ 1/2`).
- `SophieGermain/LowerBound/WellFactorableWeightsChain.lean` (Brief 113): the sieve's presifted lower pieces are well factorable weights (`piece_factor`, `piece_wf`, unconditional) and the remainder bound through `H₂`'s hypothesis (`presift_remainder_le_wf`, `wfw_pointwise`).
- `SophieGermain/LowerBound/ChenCount311WF.lean` (Brief 113): the `3/11` chain re-derived from `H₂` (`chenMainGenWFW_lower`, `chenMain311WFW_lower`, `chenCount311_lower_of_margin_wf`, `chenCount311_lower_of_wf` and `_omega`), **conditional on `wellFactorableWeights_obligation (29/50)`**; the earlier chains are untouched.
- `Audit/ObligationAuditBrief113.lean` lists the Brief 113 headlines.
- `Audit/ObligationAuditBrief110.lean` lists the new headlines.

Brief 116 adds two unconditional counts by new files only (no frozen file is edited), generated by
`tools/chen_exponent/grids116.py` from the Brief 115 route-G parameters (notes §71):
- `SophieGermain/LowerBound/ChenCover5.lean`: the cover lemma `four_mul_add_three_lt_of_tc5` and
  `eventually_four_mul_add_three_lt_tc5` at threshold `100001/100000`.
- `SophieGermain/LowerBound/ChenMargin1394.lean`, `SwitchedGrid1394.lean`, `ChenCount1394.lean`,
  `ChenChain1394.lean`: the margin, the grid (`149` columns, `10,039` cells), the headline
  `chenCount1394_lower` (factor size `X^{13/94}`, Theorem 41's constant `K`) with `_omega`,
  `_named` and `_lower_of`, and the chain `chenCount1394_le_chenCount1396`.
- `SophieGermain/LowerBound/ChenMargin748.lean`, `SwitchedGrid748.lean`, `ChenCount748.lean`,
  `ChenChain748.lean`: the same for `chenCount748_lower` (factor size `X^{7/48}`, constant
  `(21/100)·K`, the smaller constant) and the chain `chenCount748_le_chenCount1394`.
- `SanityChen116.lean` pins `chenCount1394 10 = 3` and `chenCount748 10 = 3`;
  `lean/PsiQ2/Audit/ObligationAuditBrief116.lean` lists the new headlines.
