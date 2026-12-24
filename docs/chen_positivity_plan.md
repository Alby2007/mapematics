# From distribution to positivity: a plan for the Chen-type endpoint

*Brief 71, WS4. A brief working document: planning only, no proofs. The
source extraction it rests on is §28.2 of `docs/sg_character_large_sieve.md`,
with page references. The reviewer writes the next briefs from this.*

## Where things stand after Brief 71

The Chen-type conclusion for `2p + 1` is machine-checked, conditional on
four named hypotheses
(`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap`):

- `siegelWalfisz_obligation`, not proved here and ineffective. It now
  supplies `wellFactorableBV_obligation`, `typeI_obligation` and
  `typeII_obligation`.
- `almostPrimeDistribution_obligation`: [MS2017] Hypothesis 6.3(2), the
  switched sums.
- `nonConcentration_obligation`: [MS2017] Hypothesis 6.3(3).
- `chenL3MissingSpan`: the linear sieve with its constants, which is where
  the whole positivity currently lives.

No positive Chen-weighted count is proved. The target of this plan is an
endpoint of the form "`siegelWalfisz_obligation` (plus at most one named
textbook theorem) ⇒ for every `P₀` there is a prime `p > P₀` with `2p + 1`
a `P₂`". Chen's theorem and its `2p + 1` analogue are known, so none of this
is new mathematics, and none of it is evidence about Sophie Germain primes
themselves.

## Findings that shape the plan

1. **Level 1/2 is enough everywhere.** Every input in [MS2017] Appendix A is
   at level `x^{1/2−ε}` (pp. 31–33). So the classical linear sieve in
   remainder-sum form suffices, and Iwaniec's well-factorable refinement is
   not needed. WS2's `divisorWeighted_remainder_le_of_siegelWalfisz` already
   bounds every remainder sum the main sieve and `S₂` produce.
2. **The margin is positive but small.** In floating point it is about
   `0.0614`, roughly 6% of `f(5)` (§28.2). A machine-checked version needs
   rigorous enclosures of `f(5)`, `∫_{1/10}^{1/3} F(5 − 10t) dt/t` and
   `δ(B₁)` to about two significant digits.
3. **`e^γ` cancels.** Each of `f` and `F` is `2e^γ` times a function with no
   `γ` in it, so positivity of the margin does not involve `γ`. The `V(z)`
   normalisation enters only through the ratio
   `V(x^{1/6})/V(x^{1/10}) → 3/5`, which needs a two-sided Mertens estimate
   `Σ_{y<p⩽y^θ} 1/p = log θ + o(1)`, not Mertens' third theorem with
   `e^{−γ}`. This holds provided the linear-sieve statement used is stated
   relative to `V(z)`, as both [MS2017] Lemma A.1 and GSM 203 p. 202 are.
4. **`nonConcentration_obligation` is elementary at this instance.** `B₁`
   and `B₂` contain only odd numbers once `x^{1/10} > 2`, and `n ↦ 2n + 3`
   is a bijection from `[x, 2x)` onto the odd numbers of `[2x + 3, 4x + 3)`.
   So the two counts it compares are equal (§28.2 item 4). The
   prime-number-theorem content attributed to it (the density (6.3)) is not
   in the registered statement. The assembly still needs it, as an upper
   bound.
5. **`almostPrimeDistribution_obligation` is a bilinear
   Bombieri–Vinogradov at level 1/2**, for `p₁p₂p₃ ∈ B_j` in the class
   `1 (mod r)`. It is not stronger than the literature supports. The
   project's ch. 26 machinery (Briefs 60–65) is the right engine. The new
   difficulty is that the range condition `p₂²p₁ ⩽ 4x + 3` couples the
   variables, so they must be separated first.
6. **A positive count is reachable before the linear sieve.** GSM 203
   Corollary 18.13 (pp. 190–191) derives `#{p ⩽ x : Ω(p + 2) ⩽ 7} ≫
   x/(log x)²` from the fundamental lemma (Theorem 18.11(b), proved in full
   as Theorem 19.1, pp. 195–199) and Bombieri–Vinogradov. The same argument
   for `2p + 1` needs only the level-1/2 input of WS1. It gives the first
   positive count of primes `p` with `2p + 1` having boundedly many prime
   factors, conditional on Siegel–Walfisz alone.

## The briefs

Sizes are Lean line estimates; "risk" is the main way a brief could stall.

### Brief 72: the elementary layer, and non-concentration discharged

- **Inputs:** none beyond mathlib and the library, plus
  `pntLogPowerError_of_siegelWalfisz` for item (c).
- **Work:**
  - (a) Prove `nonConcentration_obligation` with no hypothesis, by the
    parity bijection.
  - (b) A two-sided Mertens estimate: `Σ_{p⩽x} log p/p = log x + O(1)`,
    whose upper half the project has (`sum_primesLE_log_div_le_log_add_log4`).
    From it, `Σ_{y<p⩽y^θ} 1/p = log θ + O(1/log y)` and the ratio
    `V(x^{1/6})/V(x^{1/10}) → 3/5` for the instance's `g₁`.
  - (c) The density (6.3) as an upper bound,
    `#{B_j ∩ [2x + 3, 4x + 3)} ⩽ (δ(B_j) + o(1))·2x/log x`, from the Prime
    Number Theorem with log-power error by partial summation in `p₁, p₂`.
    This part is conditional on Siegel–Walfisz.
- **Endpoints:**
  - `nonConcentration_obligation_holds : nonConcentration_obligation`;
  - the Chen endpoint restated with three hypotheses (superseded: the endpoint now
    assumes Siegel–Walfisz alone, Brief 82),
    `[siegelWalfisz_obligation, almostPrimeDistribution_obligation,
    chenL3MissingSpan]`;
  - the Mertens and density lemmas.
- **Size:** 1500–2500.
- **Risk:** low for (a) and (b); moderate for (c), where two prime variables
  have a coupled range.
- **Honesty:**
  - (a) and (b) are unconditional; (c) is conditional on Siegel–Walfisz.
  - Proving a registered obligation outright is a statement about how
    degenerate the instance is. It is not a Chen-type advance.

### Brief 73: the fundamental lemma, and the first positive count

- **Inputs:** WS1 (`chenRemainder_sum_le_of_siegelWalfisz`) and the
  project's Brun machinery.
- **Work:**
  - GSM 203 Theorem 19.1 (pp. 195–199): Brun-type truncated weights `λ^±`
    with `|λ^±| ⩽ 1`, support up to `D`, and the main-term estimate at
    `κ = 1`.
  - Then Theorem 18.11(b) for the sequence `{2p + 1 : x < p ⩽ 2x}`, with
    `y = x^{1/7.8}` and level `x^{1/2−ε}`. Its remainder sum is exactly WS1's.
- **Endpoint:** `siegelWalfisz_obligation → ∀ P₀, ∃ p > P₀, p.Prime ∧
  Ω(2p + 1) ⩽ 7`, or the `k` the constants actually give. It is a positive
  lower bound `≫ x/(log x)²` for the count.
- **Size:** 2000–3500.
- **Risk:**
  - moderate: the truncation bookkeeping of Theorem 19.1, and Axiom 2's
    constant for `g₁`;
  - `u₁ = 1 + 2/(e^{0.53} − 1)` must be handled as a real number.
- **Honesty:**
  - Conditional on Siegel–Walfisz.
  - A known and much weaker result than Chen's theorem (`Ω ⩽ 7`, not
    `P₂`).
  - The first lower bound in the project for primes `p` themselves, rather
    than Brun survivors. It must be described in exactly those terms.

### Brief 74: the margin, rigorously

- **Inputs:** none (real analysis).
- **Work:**
  - Define the normalised sieve functions `F₀ = F/2e^γ` and
    `f₀ = f/2e^γ` by their closed forms on the ranges used: `F` on
    `[5/3, 4]` and at `3`, `f` at `5 − 10ε`.
  - Fix one explicit `ε` (for example `ε = 1/1000`) and prove the margin
    positive. Use monotone Riemann-sum enclosures of
    `∫_2^{u} log(t − 1)/t dt` and of the double integrals, and
    monotonicity of `f` and `F` in `s` to absorb `ε`.
- **Endpoint:** `chenMargin_pos : 0 < f₀(5 − 10ε) − ½∫ F₀(5 − 10ε − 10t)
  dt/t − ½·(3/5)·F₀(3 − 6ε)·(δ(B₁) + δ(B₂))` at the fixed `ε`.
- **Size:** 1500–3000.
- **Risk:** tedium. The margin leaves about 6% of room, so the enclosures
  must be reasonably tight. mathlib has no interval-arithmetic tactic
  (§28.2 item 3).
- **Honesty:** unconditional. It is a numerical fact about explicit
  functions.

### Brief 75: the linear sieve as one named textbook theorem, and the assembly

- **Inputs:** Briefs 72–74, WS2 and the distribution obligations.
- **Option A (recommended now).** Register `linearSieve_obligation`,
  faithful to GSM 203 p. 202 at `κ = 1` (Iwaniec's inequalities under
  Axioms 1–3 with `m = 1`), under the fidelity rule of Briefs 66–67:
  - the printed theorem must imply it;
  - state it only for `s` in the bounded ranges used (`[5/3, 5]`), with `F`
    and `f` given by the closed forms of Brief 74, so the delay-differential
    system need not be formalised;
  - the `o(1)` is written as an explicit `∀ η > 0, eventually`, uniform in
    the sequence under Axioms 1–3 with fixed constants.

  Then build `Nonempty ChenSieveOutputInput` directly from
  `linearSieve_obligation`, Siegel–Walfisz and
  `almostPrimeDistribution_obligation`:
  - `main_lower` from the lower bound with WS2 part (1);
  - `small_upper` from the upper bound summed over `p` with WS2 part (2);
  - `triplesSmall_upper` and `triplesLarge_upper` from the switched upper
    bound with Hypothesis 6.3(2) and the density of Brief 72(c);
  - `margin_pos` from Brief 74.
- **Endpoint:** `linearSieve_obligation → siegelWalfisz_obligation →
  almostPrimeDistribution_obligation → ∀ P₀, ∃ p > P₀, p.Prime ∧
  IsAlmostPrime 2 (2p + 1)`.
- **Size:** 2000–4000.
- **Risk: high.**
  - Matching the library's L2 definitions (`chenMainSiftedCount`,
    `chenSmallPrimeCorrection`, the triples corrections, the `ℕ → ℕ`
    parameters `z`, `y` and the numerology `2x + 1 < z·y³`) to the sieve
    sequences of [MS2017] §A.2–A.4.
  - Matching `V₁`, `V₂` and the singular series.
  - This brief should open with an extraction-only workstream that checks
    each L2 field against its [MS2017] counterpart. It should stop if one
    does not match.
- **Option B (later arc; done in Briefs 77–82 by Rosser's sieve, see
  `docs/linear_sieve_plan.md`).** Formalise the beta sieve itself to discharge
  `linearSieve_obligation`. Friedlander–Iwaniec ch. 11 must be opened and
  extracted first; it was not opened in Brief 71. This is likely several
  briefs and is not needed for the conditional endpoint.
- **Honesty:**
  - The P₂ endpoint is conditional on the named linear sieve and on
    Siegel–Walfisz.
  - It is the textbook Chen argument, formalised. It is not a proof of
    Chen's theorem from first principles while the linear sieve is a
    hypothesis.

### Brief 76: the switched sums from Siegel–Walfisz

- **Inputs:** the ch. 26 engine (`typeIICharacterSum_holds_QsqrtM`,
  Corollary 26.7) and the Brief 65 assembly pattern.
- **Work:**
  - Separate the variables of `B_j` by dyadic decomposition in `p₁, p₂`
    with a cut-off that handles `p₂²p₁ ⩽ 4x + 3`.
  - Prove Bombieri–Vinogradov at level `x^{1/2−ε}` for each piece `α ∗ β`
    (one factor a prime in a long range): type II at large conductors,
    Siegel–Walfisz at small conductors, exactly as for `Λ`.
  - Restrict to the class `1 (mod r)`, and correct the main term for
    `b` not coprime to `r`.
- **Endpoint:** `almostPrimeDistribution_of_siegelWalfisz`. Composed with
  Brief 75: `linearSieve_obligation → siegelWalfisz_obligation → (P₂
  endpoint)`.
- **Size:** 2500–4000.
- **Risk:** moderate to high. The variable separation, and the
  small-conductor input for the prime-factor sequence in short dyadic
  ranges.
- **Honesty:** conditional on Siegel–Walfisz. The obligation becomes
  reduced, not proved, and stays registered and frozen.

## Order and alternatives

The recommended order is 72, 73, 74, 75, 76.
- Brief 73 is optional for the P₂ goal, but it is the lowest-risk way to a
  genuine positive count of primes conditional on Siegel–Walfisz alone. It
  also builds the sieve-weight machinery Brief 75 reuses.
- Briefs 74 and 76 are independent of each other and of 73.
- After Brief 76 the Chen-type endpoint for `2p + 1` would rest on
  `siegelWalfisz_obligation` and `linearSieve_obligation` only.
  `chenL3MissingSpan` would no longer be needed, though the Brief 71
  endpoint that uses it stays as it is.

Throughout:
- Every endpoint is conditional and says so.
- Nothing is called new.
- The Brun survivor lower bound stays the only unconditional lower-bound
  result until something unconditional replaces it, and nothing in this
  plan does.

## Status after Brief 72

Brief 72 merged the plan's Briefs 72 and 73:
- non-concentration is proved outright (`nonConcentration_obligation_holds`);
  the registered instance is degenerate, as item 4 of §28.2 predicted;
- the two-sided Mertens estimates and the dimension condition for `1/(p − 1)`
  (`MertensTwoSided.lean`);
- the lower-bound fundamental lemma (`FundamentalLemma.lean`), at
  `α = 299/500` with constant `1/5`, rather than the planned `59/100` and
  `3/50` (§29.2 of `sg_character_large_sieve.md`);
- the positive count and `Ω(2p + 1) ⩽ 7`, conditional on Siegel–Walfisz alone
  (`ChenPositiveCount.lean`), with `z = x^{50/399}` rather than `x^{5/39}`.

The Chen chain now assumes `siegelWalfisz_obligation`,
`almostPrimeDistribution_obligation` and `chenL3MissingSpan`. What remains of
the plan is unchanged in substance: the rigorous margin (plan Brief 74), a
faithful linear sieve (plan Brief 75) and the switched sums (plan Brief 76).

## Status after Brief 73

Plan Brief 74 (the rigorous margin) is done, as Brief 73: `chenMargin_ge`
proves `M(1/1000) ⩾ 1/100` unconditionally (bound reached `0.011846`). The
margin available to the assembly brief is therefore an explicit `1/100` at
`ε = 1/1000`, against which its `O(ε)` and `o(1)` losses must be absorbed.
What remains: a faithful linear-sieve registration and the assembly into
`ChenSieveOutputInput` (plan Brief 75), and the switched sums (plan
Brief 76).

## Status after Brief 74

Brief 74 did the first half of plan Brief 75.
- **The linear sieve is registered** as `linearSieve_obligation`, faithful to
  GSM 203 p. 202 (fidelity reading: §31.2 of `sg_character_large_sieve.md`),
  together with a non-vacuity witness.
- **The main term `S₁` and the small-prime correction `S₂`** are bounded with
  the constants of Brief 73's margin (`chenMain_lower`, `chenSmall_upper`,
  `chenMainSmall_combined`). They assume `linearSieve_obligation` and
  `siegelWalfisz_obligation` only.
- No positive Chen-weighted count is proved.

Two extraction findings (§31.1) change the rest of the plan.
- **The window (WS0(c)).** The dyadic window `x < p ⩽ 2x` of Briefs 71–72 is
  kept. The weight lemma and the weighted-sum decomposition of the frozen chain
  are support-agnostic, and the exception bound is `(4x + 1)/q²`; nothing in
  the frozen chain forces the window `p ⩽ x`.
- **The prime 2 in the switched sums (WS0(d)).** [MS2017] sifts the switched
  sequence by the prime 2 at density `1/2`, so the switched sieve needs Axiom 1
  remainders at even moduli. The registered `almostPrimeDistribution_obligation`
  sums over odd moduli only. It is faithful, but with it the `T`-term doubles
  and the margin does not survive.

**Revised plan for Brief 75** (the switched terms and the assembly):
1. Register the switched-sums input in a form that suffices, alongside (not
   replacing) the frozen `almostPrimeDistribution_obligation`. Either:
   - Hypothesis 6.3(2) at this instance over all squarefree `r`, with main
     term `1/φ(2r)`; or
   - the switched remainder for even `n` over odd squarefree `r`, that is,
     `B_j` in classes mod `4r`.

   Check fidelity against [MS2017] p. 32 as in Briefs 66–74.
2. Bound `S₃ = Σ_j T_j` above by the upper linear sieve on the switched
   sequence at `x^{1/6}`, using the `V₁` ratio `3/5` (`V1_ratio_tendsto_chen`,
   Brief 74) and the density (6.3).
3. Assemble `2S₁ − S₂ − S₃ ⩾ c·X₁V₁(x^{1/10})` with `c = 2e^γ·(2M(1/1000) − η)`
   (`two_chenMargin_eq`), then the weighted sum and the exceptions, into
   `ChenSieveOutputInput` or directly into an almost-prime endpoint.

Plan Brief 76, the switched sums from Siegel–Walfisz, must then prove the form
Brief 75 registers. After Brief 76, the Chen-type endpoint would rest on
`siegelWalfisz_obligation` and `linearSieve_obligation` only.

## Status after Brief 75

Brief 75 carried out the revised plan above, by the first of its two options.
- **The switched distribution is registered** as
  `switchedDistribution_obligation` (`SwitchedDistribution.lean`): Hypothesis
  6.3(2) at this instance over all squarefree `r ⩽ x^{0.499}`, main term
  `W_j^{(r)}/φ(2r)`, absolute values, saving `(log x)^{−A}` for every `A`. The
  fidelity reading and a numerical sanity check are §32.2 of
  `sg_character_large_sieve.md`. `almostPrimeDistribution_obligation` is not
  edited.
- **The density** is proved as an upper bound from Siegel–Walfisz alone, with
  explicit constants `D₀ = 23/40` and `D₁ = 7/5000` in place of `δ₁ ≈ 0.499` and
  `δ₂ ⩽ 4.1·10⁻⁵` (`switchedMass_le`). The margin with these constants is still
  at least `1/100` (`chenMarginD_ge`).
- **The switched terms** are bounded by the upper linear sieve, sifting by all
  primes below `x^{1/6}`, 2 included (`switched_upper`,
  `switched_upper_normalised`).
- **The assembly** is done on the dyadic window, directly into an almost-prime
  endpoint rather than through `ChenSieveOutputInput`:
  `exists_prime_almostPrime_two_mul_add_one_of_linearSieve` gives infinitely
  many primes `p` with `2p + 1` a `P₂`. It assumes `linearSieve_obligation`,
  `siegelWalfisz_obligation` and `switchedDistribution_obligation`, none proved
  here. The η-losses total `1/200` of the normalised margin (§32.4).

This is the analogue of Chen's theorem for `2p + 1`, a known result,
formalised; it is not about Sophie Germain primes.

**Brief 76's task.** Derive `switchedDistribution_obligation` from
`siegelWalfisz_obligation`: the switched sums `T₁`, `T₂` are bilinear in
`p₁p₂` against `p₃`, so the route is the type-II (bilinear) Bombieri–Vinogradov
machinery of Briefs 62–65 with the even moduli `2r` included. After Brief 76
the `P₂` endpoint for `2p + 1` would rest on `linearSieve_obligation` and
`siegelWalfisz_obligation` only.

## Status after Brief 76

Brief 76 carried out Brief 76's task above.
- **A Bombieri–Vinogradov bound for window convolutions** is proved
  unconditionally (`sum_norm_apDiscrepancy_windowConv_le`,
  `ConvolutionBV.lean`): for `c = 1_{[Y₁, Y]}·(α ∗ β)` with `|α|, |β| ⩽ 1` and
  `α` supported in `[K₀, K₁]`, the sum over `q ⩽ Q` of the discrepancies at the
  class `1` is bounded through the character expansion, the primitive
  reduction, a small-conductor hypothesis on `β` (an ordinary hypothesis, not
  an obligation) and Theorem 24 on dyadic blocks.
- **The small-conductor input for primes** comes from Siegel–Walfisz by
  orthogonality (`primeCharSum_small_of_siegelWalfisz`).
- **The switched weights factor exactly** as `a_j = α_j ∗ β`
  (`switchedA_eq_conv`), `α_j` bounded by `1` and supported in
  `[x^{2/5}, 7x^{2/3}]`, `β` the primes `⩾ x^{1/10}`; the remainder sum is a sum
  of discrepancies at the moduli `2r` (`switchedRemSum_le`).
- **`switchedDistribution_obligation` follows from Siegel–Walfisz**
  (`switchedDistribution_of_siegelWalfisz`), and with Brief 75,
  `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`
  gives infinitely many primes `p` with `2p + 1` a `P₂`, assuming
  `linearSieve_obligation` and `siegelWalfisz_obligation` only.

*(Brief 76 record, superseded by Brief 82: the linear sieve is now proved; see
"Final status (Brief 82)" below.)* **What remained** was the two classical theorems themselves: the linear sieve
(the Jurkat–Richert theorem, registered as `linearSieve_obligation`) and the
Siegel–Walfisz theorem (`siegelWalfisz_obligation`). Neither is proved here,
and Siegel–Walfisz is ineffective. This is the analogue of Chen's theorem for
`2p + 1`, a known result formalised, not a new one; it is not about Sophie
Germain primes.

## Final status (Brief 82)

The linear sieve is proved: `linearSieve_proved : linearSieve_obligation`
(`LinearSieveProof.lean`, Briefs 77–82, no premises). With it,
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` gives infinitely many primes
`p` with `2p + 1` a `P₂`, and its only premise is `siegelWalfisz_obligation`. **Chen's
argument for `2p + 1` is machine-checked conditional on the Siegel–Walfisz theorem
alone, which is not proved here and is ineffective.** What remains of this plan is
Siegel–Walfisz itself. This is the analogue of Chen's theorem for `2p + 1`, a known
result formalised, not a new one; it is not about Sophie Germain primes, and Brun's
survivor bound remains the only unconditional lower-bound result.
