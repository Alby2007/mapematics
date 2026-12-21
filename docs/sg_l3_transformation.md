# The L3 transformation specification: what exact theorem turns well-factorable distribution estimates into the four L2 sieve-output hypotheses

**Status**: specification, dated 2026-12-21. Brief 49, Workstream 2. **No
part of the linear sieve machine is implemented here or anywhere in the
project. No distribution estimate is touched. No Chen-type claim is
advanced.** The document answers exactly one question at instantiation
granularity — what mathematical theorem would turn the well-factorable
distribution estimates into the four L2 hypotheses of
`ChenSieveOutputChain.lean` — with the formalization costs separated and
priced, ending in a decision document. The decision itself is the reviewer's
and the user's, not this document's.

Sources re-opened and re-read for this document, never memory: [MS2017]
Matomäki–Shao, arXiv:1512.03213 (Appendix A in full, Hypothesis 6.3 verbatim,
pages 15–16 and 29–33 of the arXiv PDF); [Iwaniec1980] Acta Arith. 37,
307–320 (scan); [FI2010] Friedlander–Iwaniec, *Opera de Cribro*, at the
snippet standard established in Brief 48; the Brief-46 external audit
`docs/sg_extern_linear_sieve.md`; the project's own
`ChenSieveOutputChain.lean`, `ChenDecomposition.lean`, `AnalyticObligations.lean`,
`WellFactorable.lean` at HEAD.

## 1. The question and the shape of the answer

The machine-checked map (`ChenMap.lean`) names the gap:
`chenL3MissingSpan : ChenDistributionInputs → Nonempty ChenSieveOutputInput`.
The question of this document: what theorem, instantiated how, at what cost,
would fill it?

The answer shape, in one paragraph, before the detail: the missing theorem
is **the linear sieve with well-factorable error term** — Friedlander–Iwaniec
Theorems 12.19/12.20, cited in [MS2017] as Lemma A.1 — instantiated **four
times, not once**: once for the main sum S1 (lower bound, `f(s)`), once per
prime-block for the small correction S2 (upper bounds, `F(s)` at shifted
`s`), and once each for the two switched correction sums T1/T2 (upper
bounds, `F(s)` at a *different sieve parameter* `z = x^{1/6}`). The four
chains differ in dimension of difficulty, in the local density, in the
uniformity demanded of the distribution input, and in which piece of
Hypothesis 6.3 they consume. A single generic "apply the linear sieve"
statement would obscure exactly the differences that determine the cost.

## 2. The instance: Matomäki–Shao at the Sophie Germain specialization

MS prove a *generalized* Chen theorem for admissible pairs of linear forms
`L_i(n) = u_i n + v_i`. The project's instance — values `2p+1` for primes
`p` — is the specialization:

| MS object | SG instance | Note |
|---|---|---|
| `L1(n) = u1·n + v1` | `n` (`u1 = 1, v1 = 0`) | the prime variable |
| `L2(n) = u2·n + v2` | `2n + 1` (`u2 = 2, v2 = 1`) | the sifted value |
| admissibility determinant `u2v1 − u1v2` | `−1` | coprimality conditions collapse to parity |
| `ω_n` | prime indicator, `n ≤ x`-scale | unweighted in the project |
| sieve truncation `z` | `x^{1/10}` | the witness `chenWitnessZ` of Brief 49 |
| switching range endpoint `y` | `x^{1/3−ε}`, `ε = 1/60` — i.e. `x^{19/60}` | `chenWitnessY` |
| level of distribution | `D = x^{1/2−ε}` | the well-factorable level |

The admissibility determinant being `−1` simplifies the instance materially:
the coprimality conditions `(r, u_i(u_2v_1 − u_1v_2)) = 1` of Hypothesis 6.3
reduce to `(r, 2) = 1` — only odd moduli carry mass — and the local density
functions of §A.3/§A.4 collapse to the familiar `1/φ`-shapes of prime
distribution (§3.1 below). The singular series `S(L)` of the instance is the
Sophie Germain / twin-prime constant up to normalization — nonzero, which is
the arithmetic-content point the whole construction rests on.

A caution on scales, stated once: MS weigh sequences by `ω_n` and normalize
`X` by `Σω_n`; the project counts exactly. The transformation theorem of
this document is indifferent to the normalization — it produces sieve-output
estimates of shape `main-term·V(z)·(F or f ± o(1)) ± remainder` — but the
final assembly of constants `c₁…c₄` is chain-specific bookkeeping, priced in
§8, not part of the transformation theorem itself.

## 3. The four instantiation chains

For each chain, against the literature re-opened: sieve dimension; local
density at the instance; sieve level; sifting parameter `z`; resulting
`s`-value; main-term expression; remainder structure; required uniformity;
the exact L2 proposition the chain would discharge.

### 3.1 Chain 1 — the main sum S1 (`main_lower`)

**The quantity**: `chenMainSiftedCount x (z x)` — the count of values
`2p+1` (`p ≤ x` prime) coprime to `P(z)`. In MS: `S(A, x^{1/10})` for the
sequence `A = (a_m)`, `a_m = ω_n·1_{L1(n) ∈ P}` at `m = L2(n)` — verbatim
§A.2.

**Consumed bound**: the linear sieve **lower** bound, `f(s)` — Lemma A.1's
second inequality. This is the chain where the *lower* sieve function lives;
all others consume upper bounds. The margin arithmetic of the whole argument
depends on `f(5) > 0` — positivity of the lower sieve function at `s = 5`,
which is precisely the dimension-1 linear sieve's sharp feature (f(s) = 0
for s ≤ 2, positive and increasing after).

**Sieve dimension**: 1 — the linear sieve. Verified against Lemma A.1's
dimension hypothesis verbatim: `∏_{z1≤p<z2} (1 − g(p)/p)^{-1} ≤ K·(log z2/log z1)`,
the Iwaniec dimension-1 condition; at the instance `g(p)/p = 1/(p−1)` for odd `p`
so the product telescopes against Mertens with `K` absolute.

**Local density at the instance**: `g1(d) = 0` for even `d`, and
`g1(d) = d·φ(u1)/φ(u1·d) = d/φ(d)` for odd `d` (using `u1 = 1`) — so
`g1(p)/p = 1/(p−1)` at odd primes, the density of the prime distribution in
APs. The sieve model `|A_d| = g1(d)/d·X + r(A,d)` is exactly the
distribution-in-APs statement with `X` the total mass — this is *why* the
remainder is a distribution estimate.

**Sieve level**: `D = x^{1/2−ε}` — the level of the well-factorable
coefficient functions, Lemma A.1 verbatim. **Sifting parameter** `z = x^{1/10}`.
**Resulting s-value**: `s = log D/log z = (1/2 − ε)/(1/10) = 5 − 10ε` —
with `ε = 1/60`, `s = 29/6 ≈ 4.83`.

**Main term**: `X·V1(x^{1/10})` with
`V1(z) = ∏_{p<z, p|u1, p∤u2}(1 − 1/p)·∏_{p<z, p∤u1u2(u1v2−u2v1)}(1 − 1/(p−1))`
(verbatim §A.3) — at the instance the first product is exactly empty
(`u1 = 1` has no prime divisors) and the second runs over odd `p < z`
(since `u1u2(u1v2 − u2v1) = ±2`, the condition `p ∤ u1u2(u1v2 − u2v1)` is
exactly oddness); `V1(x^{1/10}) ≍ S(L)/log x` by the dimension-1
Mertens analysis with the singular series factored out (§A.5's explicit
decomposition). `X` at the instance is the weighted prime count over `log`,
scale `x/(log x)²` when `Σω ~ x/log x`. **The `x/(log x)²` scale of the L2
hypothesis arises as `X·V1`**: density-sum times sieve factor — this is the
chain where the scale is *created*, and the other chains inherit it by
comparison.

**Remainder structure**: `Σ_{l<L(ε)} Σ_{d|P(z)} λ⁻_l(d)·r(A,d)` with
`λ⁻_l` **well-factorable of level D**, `L(ε) = e^{1/ε³}` pieces — verbatim
Lemma A.1. At the instance the consumption is Hypothesis 6.3(1) **first
case**: the sum `Σ_r μ(r)²λ_r(Σ_{n: r|L2(n), L1(n)∈P} ω_n − (u1/φ(ru1))·Σω_n/log L1(n))`
bounded by `(log x)^{-10}·Σω_n` — a Bombieri–Vinogradov-scale estimate
**averaged over well-factorable coefficients**. The power-of-log saving
(`(log x)^{-10}`) dominates the `L(ε)`-fold multiplicity and the main term's
own scale — this is why `(log x)^{-A}` rather than fixed-epsilon control is
the required shape.

**Required uniformity**: the distribution estimate must hold for *every*
well-factorable `λ` of level `x^{1/2−ε}` — an uncountable family indexed by
the factorizations — with the constant uniform. This is the sense, made
exact, in which the input is stronger than classical BV: not one remainder
sum but all bilinearly-factorable ones simultaneously. (Classical BV is the
degenerate case `λ` supported trivially; the well-factorable family is what
the sieve's truncation actually generates.)

**The L2 proposition discharged**: `main_lower` —
`c₁·(x/(log x)²) ≤ chenMainSiftedCount x (z x)` eventually. The constant
`c₁` packages `f(5−10ε)`, the singular series, and the `V(z)`-asymptotics —
explicit in principle, since `f` on `[3,5]` has the closed form the external
project *proved* (§6) — but the packaging is assembly bookkeeping, §8.

### 3.2 Chain 2 — the small correction S2 (`small_upper`)

**The quantity**: `chenSmallPrimeCorrection x (z x) (y x)` — in switched
form, `Σ_{q ∈ [z,y) prime} |{m ∈ support : q | m}|`. In MS:
`Σ_{x^{1/10} ≤ p < x^{1/3−ε}} S(A_p, x^{1/10})` — a *sum over primes of sieve
counts of the divisibility subsequences* `A_p = (a_{pm})`. The switching the
project machine-checked in Brief 48 (`sum_smallCount_eq_smallPrimeCorrection`)
is the counting identity identifying the two forms; the sieve machinery
consumes the MS form.

**Consumed bound**: **upper** bounds, `F` — one application of the linear
sieve *per prime* (in dyadic blocks), not one application overall. This is
the chain whose structure most differs from the generic picture.

**Sieve dimension**: 1, same density family — `g1` — but evaluated on the
divisibility subsequence: the model becomes
`|A_{pd}| = g1(p)/p·g1(d)/d·X + r` — the density *multiplies*, and the
effective main term carries the factor `g1(p)/p ≈ 1/p`.

**Sieve level**: `D/p` per prime — the level *drops* by the prime factor,
verbatim §A.3: `s = log(x^{1/2−ε}/P)/log x^{1/10} = 5 − 10ε − 10·log P/log x`
for `P` the dyadic block endpoint. **Resulting s-values**: a *continuum* —
`5−10ε−10t` for `t = log p/log x ∈ [1/10, 1/3−ε]`. The summation over primes
converts against the density factor `g1(p)/p ≈ 1/p` into the integral
`½∫_{1/10}^{1/3−ε} F(5 − 10ε − 10t)·dt/t` of §A.3's final assembly — the
same integral appearing in the numerology `f(5) − ½∫F − …` of §A.5. **This
integral conversion is chain-specific work**: partial summation against the
prime density, priced in §8, and it is where the `dt/t` shape comes from.

**Remainder structure — the decisive difference**: verbatim §A.3, the input
is Hypothesis 6.3(1) **second case**: `λ = 1_{p∈[P,P')} ∗ λ'` — a prime
indicator convolved with a well-factorable function of level `x^{1/2−ε}/P`.
The distribution estimate must therefore hold not merely for well-factorable
coefficients but for *prime-shifted* well-factorable coefficients — the
bilinear structure now has one factor supported on primes in a dyadic range.
This is exactly the type-II-shaped input the MS paper establishes for its
own sequence; for the specification what matters is that chain 2 consumes a
**strictly stronger uniformity** than chain 1, visibly, in the hypothesis
text itself.

**The L2 proposition discharged**: `small_upper` —
`chenSmallPrimeCorrection ≤ c₂·(x/(log x)²)`. `c₂` packages the integral
`½∫F(5−10ε−10t)dt/t` — numerically significant in the margin (it is the
largest negative contribution). The `F`-values enter over the continuum
`s = 5−10ε−10t` for `t ∈ [1/10, 1/3−ε]`: at `ε = 1/60` this is
`s ∈ [5/3, 23/6] ≈ [1.67, 3.83]` (the upper end at `t = 1/10`, the lower at
`t = 1/3−ε` where `ε` cancels exactly) — spanning the regime boundary at
`s = 3`, so both the closed-form `[3,5]` piece and the constant-initial
`2e^γ` piece of `sF(s)` on `[1,3]` are load-bearing, not just one regime.

### 3.3 Chain 3 — the small triples T1 (`triplesSmall_upper`)

**The quantity**: `chenTriplesSmallCorrection` — triples `(p1,p2,p3)` in the
small-type range (`p1 ∈ [z,y)`, `p2 ∈ [y, √(N/p1)]`, `p3 ≥ z`, product a
sifted value). In MS §A.4: `T1 = Σ_{m ∈ P} b(1)_m ≤ S(B(1), x^{1/6})` —
**the switched sequence**: `b(1)_m = ω_n·1_{L2(n) ∈ B1}` at `m = L1(n)` —
the roles of the linear forms reversed, the almost-prime condition moved to
`L2`, the prime condition now decorating the sifted sequence itself. Two
structural observations, verbatim: (i) `Tj` counts *primes* in the switched
sequence, bounded above by the sieve count at `x^{1/6}` — the inequality
`Tj ≤ S(B(j), x^{1/6})` is a trivial domination, not sieve machinery;
(ii) the level of sifting is **different**: `z = x^{1/6}`, not `x^{1/10}`.

**Consumed bound**: upper, `F(s)` at `s = log D/log z = (1/2−ε)/(1/6) =
3 − 6ε` — matching the spec's expectation (`x^{1/6}`, `s = 3−6ε`).

**Sieve dimension and density**: dimension 1, but the density is `g2` —
`g2(d) = d·φ(u2)/φ(u2·d)` for `(d, u1(u2v1−u1v2)) = 1`, else 0 — at the
instance again `1/(p−1)`-shaped on odd primes, now measuring divisibility of
`L1(n)` rather than `L2(n)`. The sieve model input is Hypothesis 6.3(2):
almost-prime distribution in APs — verbatim extracted in Brief 48 — for
`j = 1` the `B1`-set.

**Main term**: `X1·V2(x^{1/6})` where `X1 = Σ_{n: L2(n) ∈ B1} ω_n` is the
*density of the B1-type almost-primes*, estimated through Hypothesis 6.3(3)
(non-concentration): `X1 ≤ (u2/φ(u2))·(δ(B1) + o(1))/(log x)·Σω_n` with
`δ(B1)` the *double integral* `∫_{1/10}^{1/3−ε}∫_{1/3−ε}^{(1−α1)/2} dα2 dα1/(α1α2(1−α1−α2))`
(verbatim (6.3)). **This is the chain where the non-concentration obligation
lives** — the sieve does not produce the `δ(B1)` factor; it consumes it.
`V2` shares the `S(L)/log x` scale with `V1` up to the explicit ratio
`V(x^{1/6}) = (3/5 + o(1))·V(x^{1/10})` of §A.5 — the `3/5` appearing in
the final numerology `½·(3/5)F(3)·δ(B2)` is exactly this ratio of sieve
factors at the two sifting levels.

**Remainder structure**: well-factorable of full level `x^{1/2−ε}`
(Hypothesis 6.3(2) has no second case) — same uniformity as chain 1 but for
the *almost-prime* distribution, an input of type-II character in the
literature.

**The L2 proposition discharged**: `triplesSmall_upper` — `c₃` packages
`F(3−6ε)·(3/5)·δ(B1)`-scale contributions.

### 3.4 Chain 4 — the large triples T2 (`triplesLarge_upper`)

Identical machinery to chain 3 with `B2` in place of `B1` — the range
`p1 ∈ [x^{1/3−ε}, √(N/p1)]`-type — and the density integral
`δ(B2) = ∫_{1/3−ε}^{1/3}∫ …` (verbatim (6.3)). One structural difference
worth naming: `δ(B2) → 0` as `ε → 0` (§A.5 uses this), so the large-triples
contribution is *small in epsilon* — the chain needs no numerical sharpness,
only the correct scale. The integral-conversion work of chain 2 does **not**
appear here; the corrections enter directly as sieve outputs. Discharges
`triplesLarge_upper` with `c₄` packaging `F(3−6ε)·(3/5)·δ(B2)`.

### 3.5 What the four chains share, and what they do not

Shared: the dimension-1 linear sieve with well-factorable error term (the
one theorem); the `L(ε)`-piece remainder bookkeeping; the `V(z)`-Mertens
analysis; the instance densities. Not shared: lower vs upper `f`/`F` (chain
1 vs the rest); single vs per-prime-block application (chain 2 unique);
sifting level `x^{1/10}` vs `x^{1/6}` (chains 1–2 vs 3–4); the uniformity
case of Hypothesis 6.3 consumed (first case, second case, j=1, j=2 — all
four distinct); the density-integral conversion (chains 3–4 only, through
non-concentration). Treating the four as one application would hide, in
particular, the prime-convolved uniformity of chain 2 and the
different-level structure of chains 3–4 — which is where the type-II
character of the required input actually lives.

## 4. The transformation theorem, stated as a specification

The exact theorem the four chains consume, in the obligation style of
`AnalyticObligations.lean` — a skeleton, stated here as specification text,
not added to the library in this brief (spec item 6: specification, not
implementation):

```lean
/-- SPECIFICATION SKELETON — the linear sieve with well-factorable error
term, after [FI2010] Theorems 12.19/12.20 as cited in [MS2017] Lemma A.1.
Not compiled in this brief; shapes precise enough to sharpen the cost
analysis. The sequence type, density model, and remainder shapes follow the
project's existing WellFactorable interface. -/
def linearSieveWellFactorable_obligation : Prop :=
  ∀ (A : ℕ → ℝ) (hA_nonneg : ∀ m, 0 ≤ A m) (hsupp : finite support) →
  ∀ (g : ℕ → ℝ) (X D z : ℝ) (r : ℕ → ℝ),
    dimension_one_hypothesis g →
    sieve_model A g X r →                      -- |A_d| = g(d)/d·X + r(d)
    ∀ ε > 0, ∃ (L : ℕ) (λplus λminus : Fin L → ℕ → ℝ),
      (∀ l, WellFactorable (λplus l) D) ∧ (∀ l, WellFactorable (λminus l) D) ∧
      L ≤ Nat.ceil (Real.exp (1/ε^3)) ∧
      siftedCount A z ≤ X * V g z * (F (s D z) + C ε) + remainderSum λplus r ∧
      siftedCount A z ≥ X * V g z * (f (s D z) - C ε) - remainderSum λminus r
```

The skeleton is deliberately schematic at `dimension_one_hypothesis`,
`sieve_model`, `V`, `siftedCount` — each is a definable project artifact,
and their exact shapes are part of the cost in §7. What is *not* schematic,
because the chains fix it: the quantifier structure (the weights exist per
`ε`, are well-factorable at level `D`, number at most `L(ε)`), the
main-term shape `X·V·(F or f ± O(ε))`, and the remainder shape
`Σ_l Σ_d λ±_l(d)·r(d)` — a finite sum of well-factorable-weighted remainder
sums. **The remainder is not one distribution input but a finite family —
and Hypothesis 6.3's uniformity quantifies over exactly this family.** That
is the precise sense in which the transformation consumes the distribution
estimates.

A second skeleton, for chain 2's distinctive input:

```lean
def primeConvolvedWellFactorable_obligation : Prop :=
  -- Hypothesis 6.3(1) second case at the instance: distribution in APs of
  -- the prime-valued sequence, against coefficients λ = 1_{p∈[P,P')} ∗ λ'
  -- with λ' well-factorable of level x^{1/2−ε}/P.
```

These skeletons name shapes only. No proof obligation is created, no proof
work done.

## 5. The delay-differential-equation cost separation

The sieve functions are not closed-form expressions. Verbatim from Lemma A.1
(re-extracted for this document):

```
sF(s) = 2e^γ            if 1 ≤ s ≤ 3
sf(s) = 0               if 1 ≤ s ≤ 2
(sF(s))' = f(s − 1)     if s > 3
(sf(s))' = F(s − 1)     if s > 2
```

a system of *delay* differential equations with regime structure (the
initial behavior changes at `s = 3`/`s = 2`, and the retarded argument
`s − 1` propagates the regimes upward) and continuity requirements (`F, f`
continuous on `[1, ∞)`). The investigation separates three costs explicitly,
and the document states plainly: **a successful formalization of the
functions is not a completed linear sieve**.

**(a) Formalizing the DDE definitions and basic properties.** Two distinct
formalization paths exist, and the external project demonstrates one of them:
the series-expansion path — define the iterated-integral family `g` of
[I71, (3.1)–(3.3)] (`g₂` explicit on `[2,4]`,
`g_{n+1}(s) = ∫_s^∞ g_n(t−1)/(t−1) dt`), define `f, F` as the even/odd
series `fSieve s = ∑' g(2n+2) s`, `FSieve s = ∑' g(2n+3) s`, then *prove*
the delay structure as theorems (`hasDerivAt_FSieve`, `hasDerivAt_fSieve_*`,
which the external project has, machine-checked) rather than encode it.
The alternative direct-DDE path (define solutions of the retarded system
abstractly) has no advantage here — the series *is* the classical
construction. Cost drivers: the iterated-integral recursion, convergence of
the series, the derivative identities, continuity. This is real analysis
formalization of a kind mathlib is moderately well-equipped for (parametric
integrals, series of functions), but the retarded structure is nonstandard
engineering. The external project's evidence: this layer exists there at
full strength.

**(b) Proving the required inequalities for `F(s)` and `f(s)`.** What the
chains need numerically: `f(5−10ε)` bounded below *strictly positively*;
`F` controlled on the continuum `[1.5, 4.83]` for the chain-2 integral; the
final numerology `f(5) − ½∫_{1/10}^{1/3} F(5−10t)dt/t − ½·(3/5)F(3)·δ > 0`
— a *strict numerical inequality* involving the functions, their integrals,
and `e^γ`. In the literature this is "shown for instance in [10, Chapter
11]" — computation against the closed forms on `[2,4]`/`[3,5]` plus
monotonicity arguments beyond. Costs: the closed forms themselves
(`f(s) = 2e^γ·log(s−1)/s` on `[2,4]` in the standard normalization — the
external project proved the exact formulas on both initial intervals,
including correcting a sign misprint in the published paper); rigorous
numerical integration of the closed forms; the monotonicity/regime
comparisons. This is computer-verifiable real analysis of a classical kind —
finite, decidable-in-principle, and **entirely independent of the sieve
machine** — but it is not small: rigorous quadrature with explicit error
bounds in Lean is its own discipline.

**(c) Connecting those inequalities to the arithmetic sieve theorem.** The
`F`/`f` of the DDE enter the arithmetic theorem as the main-term factors of
Lemma A.1 — the connection *is the proof of the linear sieve itself*: the
Buchstab iteration, the Rosser truncation analysis, the sifting-limit
passage where the DDE emerges as the continuous limit of the combinatorial
recursion. This is the bulk of the machine, the part the external project
represents at 1971 strength. Cost (c) dwarfs (a) and (b) combined — and
crucially, **(a) and (b) can be completed without (c) and would prove
nothing about sieves**: the evaluation `F(3) = 2e^γ·…` is a fact about a
system of retarded ODEs, not a sieve fact, until (c) exists. The three price
tags are separate, and (c) is the expensive one.

## 6. Mining Brief 46 — the five questions, answered precisely

The external audit (full-strength formalization of Iwaniec's 1971 machine,
classical remainder, `BUILD_EXIT:0` at its own pin, kernel-audited) is the
reference point. The key question is not whether a linear sieve has been
formalized — it has — but **how much of the machine survives when its
remainder input changes to the one Chen actually needs**.

**Q1 — which definitions and results are reusable mathematically?**
- *Fully, unchanged*: the combinatorial sieve core — truncation inequalities
  (`siftedCount_le_sum`/`sum_le_siftedCount` at arbitrary truncation
  functions, the Rosser `D±` supports and their recursive construction, the
  pointwise sieve property, the Buchstab iteration machinery). None of this
  mentions the remainder; it is exact finite combinatorics.
- *Fully, unchanged*: the entire sieve-function layer (§5(a)) — the `g`
  family, the series definitions, the derivative identities, the evaluations
  (`f(2) = 2`, `F(3) = 2e^γ − 3` in their normalization), the exact formulas
  on the initial intervals. The DDE knows nothing about remainders.
- *Substantially*: the main-term conversion machinery — the singular-series
  analysis, the `V(z)`-Mertens manipulations, the sifting-limit bookkeeping —
  modulo the caveat in Q4.

**Q2 — which depend on the classical remainder hypothesis?** The *final
theorems* only — `theorem1_full` and its relatives — whose hypothesis `(*)`
is the pointwise per-divisor control `|M_d − y/d| ≤ 1`. Crucially, the
dependence enters **at the last inch of the machine**: the combinatorial
inequality `S ≤ Σ_{d∈D+} μ(d)|M_d|` is remainder-free; the conversion of the
right side into `main term + remainder` writes `|M_d| = g(d)/d·X + r_d` and
*collects* `Σ r_d` — and it is only the *treatment* of that collected sum
that the classical hypothesis controls (trivially: each term ≤ 1, count the
support). The well-factorable refinement re-treats exactly this collected
sum and nothing else — see Q3.

**Q3 — which survive replacement by well-factorable remainder estimates?**
Everything except the last inch — but the replacement inch is a different
paper with real content. Iwaniec 1980 (scan re-read for Brief 48/48a) does
not rebuild the sieve: it re-forms the remainder. The mechanism, visible in
the paper's structure: the Rosser truncation supports `D±` factor —
divisors in the support admit decompositions controlled by the construction's
own parameters — and the remainder sum re-sums into a finite number of
*bilinear* pieces, each a well-factorable coefficient against `r_d`. The
surviving mass is therefore large and precise: the entire combinatorial core,
the sieve functions, the main-term conversion, and even the truncation
supports themselves are inputs to the refinement. What does **not** survive:
the final assembly `theorem1_full` as a *finished artifact* — its conclusion
shape is wrong for the application, and it cannot be patched citation-style;
the assembly must be re-run through the re-formed remainder. Honest verdict:
**most of the machine survives mathematically, and the part that does not is
exactly the part Iwaniec wrote the 1980 paper to replace**.

**Q4 — what additional machinery does the adaptation require?** (i) The
factorization analysis of the Rosser supports — the combinatorial heart of
the 1980 paper: divisors `d = p1⋯p_l` in `D±` split as products across a
parameter-determined interface, with the parity/depth conditions tracked —
exact finite combinatorics, but intricate and genuinely new work (the
external project has nothing of it). (ii) The bilinear re-summation and the
`L(ε)`-piece decomposition — finite bookkeeping. (iii) The interface itself —
**already in PsiQ2**: `WellFactorable.lean` gives the faithful definitions,
the rearrangement algebra, and the crucially correct mechanism
`weightedRemainder_le_of_bilinear_control` — the factorized weighted
remainder *is exactly* a bilinear sum, machine-checked. (iv) The Mertens/density
inputs at the required strength — see Q5.

**Q5 — do the external project's PNT dependency and mathlib-version mismatch
affect reuse?** Both affect *port*; neither affects *reference-guided
rewrite* in the same way, and the distinction matters. The mathlib mismatch
(`v4.35.0` vs this project's pin; module-system vs non-module style) makes
verbatim porting a migration — the Brief-46 audit priced it at
weeks-to-months with the review cost dominant, and nothing in this document
changes that. The PNT dependency is subtler and more interesting: the 1971
machine's main-term analysis consumes strong Mertens forms (the vendored
de la Vallée Poussin PNT, 17k lines, proved but cargo). The Chen application
needs the main term only up to `O(ε)` *relative* precision at fixed `s` —
the classical dimension-1 analysis — and whether PNT-strength Mertens is
actually required *there* is the open calibration question Brief 46's
exponent-16 answer (`IEANTN/Mertens.lean`, Goldmakher-elementary explicit
forms) already half-addresses: elementary explicit Mertens exists and may
suffice for the sifting-limit bookkeeping at fixed dimension, but this was
not resolved in Brief 46 and is not resolved here — it is a named
sub-question of path (a) in §8, because it decides whether the 17k-line
cargo is load-bearing or discardable.

## 7. The reuse matrix — final verdicts

| Mathematical component | Existing formalisation | Remainder condition | Reusable? | Adaptation cost |
|---|---|---|---|---|
| Sieve weights (Rosser `D±` supports, truncation inequalities) | external project | classical — **but remainder-free in fact** | **yes — mathematically, reference-guided**: exact finite combinatorics, no remainder dependence anywhere; the port/migration cost is engineering, the mathematics transfers unchanged | medium: rewrite at our pin guided by their blueprint; no design risk (structure known), volume real |
| Linear-sieve main term (conversion machinery, `V(z)` analysis, sifting-limit bookkeeping) | external project | classical | **partially**: the machinery survives; the final assembly must be re-run through the re-formed remainder — it is the re-assembly site, not a finished artifact | medium-large: the conversion plus the re-assembly, with the Mertens-strength question (§6 Q5) deciding the cargo |
| `F(s)` | external project | **independent of remainder entirely** | **yes — fully, mathematically**: definition series, derivative identities, closed forms, evaluations all remainder-free; the highest-value reuse in the matrix | small-medium: real-analysis volume; no design risk; the misprint corrections already mapped |
| `f(s)` | external project | **independent of remainder entirely** | **yes — fully**, identically; and note the lower function is the one the margin positivity rests on | small-medium, same |
| Well-factorable remainder interface | PsiQ2 | well-factorable | **yes — existing work, machine-checked at HEAD**: faithful definitions, rearrangement algebra, the bilinear-control mechanism | zero for the interface; the factorization analysis of the supports (§6 Q4(i)) is the real cost, weeks-to-months-scale, exact combinatorics |
| Distribution-to-sieve bridge | missing | well-factorable | **to build** — this document's subject: the four instantiation chains of §3 plus the uniformity packaging of Hypothesis 6.3 | the full cost of paths (a)/(b) in §8 — this is the missing span itself |

Every "to establish" cell of the spec's template is resolved: the sieve
weights and main term are **reusable mathematically with the assembly caveat
named**; `F`/`f` are **fully reusable**; nothing in the matrix remains open.

## 8. The decision document — three paths, costed

The fork, priced against the evidence. Uncertainties named per component.
The decision is the reviewer's and the user's; this section makes it
makeable.

**Path (a) — formalize the required linear-sieve machinery.** Components:
(i) the sieve functions — small-medium, reference-guided, no design risk;
(ii) the combinatorial core — medium, same; (iii) the main-term conversion —
medium-large, with the Mertens-strength sub-question deciding whether the
17k-line PNT cargo is load-bearing (named uncertainty); (iv) the Iwaniec-1980
remainder reformation — weeks-to-months, exact combinatorics, no external
template *in the project* but the 1980 paper is short and the interface
already exists here; (v) the four instantiation chains of §3 — the
chain-specific work this document identifies: the prime-blocked uniformity
packaging (chain 2), the integral conversions (chains 2–4), the `V`-ratio
bookkeeping, the final constants — medium, parallelizable once (i)–(iv)
exist. Aggregate, in the route document's calibration: **multi-month but
finite, with the distribution inputs untouched by all of it** — the sieve
machine is downstream infrastructure for estimates that do not yet exist.
The honest ordering observation: nothing in path (a) reduces path (b) by a
single line, and path (a) without path (b) proves the sieve bounds for
sequences nobody can yet feed it.

**Path (b) — build the large-sieve and distribution foundations.** The rock,
restated from Brief 46 with nothing weakened: Bombieri–Vinogradov at level
`1/2` in the well-factorable uniformity (Hypothesis 6.3's exact shapes), the
large sieve and Siegel–Walfisz beneath it, the type-II inputs for chains
2–4. Cost: the dominant cost of the entire route, unchanged by anything in
this document — **the analytic inputs are where they were**. What this
document adds to the picture: the uniformity is now precisely specified —
not "BV-like" but the exact two-case well-factorable family of Hypothesis
6.3(1) plus the almost-prime cases of 6.3(2) — which *sharpens* path (b)'s
target without enlarging it: the cases are all instances of one bilinear
framework, and the PsiQ2 interface already types them.

**Path (c) — revise the Chen architecture.** The transformation analysis
shows the published theorem needs **no materially different interface**: the
four-chain structure is the literature's own, the project's L2 hypotheses
match it exactly, the well-factorable interface is the correct remainder
shape, and the exception/dominance/numerology cluster is machine-checked and
closed. The evidence *against* revision is now strong: the consistency audit
passed with the literature's own parameters, the dominance blocker closed at
exactly those parameters, and every piece of the MS architecture has a typed
home in the project. Residual revision pressure exists only at the margins —
the exact weight normalizations (MS's `ω_n`-weighted vs the project's exact
counts) and the constant packaging — priced as small assembly work within
path (a), not as architecture. **Verdict: path (c) is dominated; no revision
is indicated by anything this investigation found.**

The pricing summary, plainly: path (b) is the irreducible core and was
always the decision; path (a) is real but finite infrastructure whose only
correct role is to be ready when (b) lands; the transformation analysis of
this document makes the junction exact — four chains, two uniformity cases,
one theorem — so that when the fork is taken, nothing about the interface
needs to be rediscovered. The one genuinely new cost fact this document
establishes: the external machine is **mostly reusable mathematically** —
the remainder-dependent inch is small — and the reference-guided path
through it is cheaper than the greenfield estimate the route document
carried, by the margin the reuse matrix measures.

## 9. Honesty footer

This document is a specification. Nothing in it is a theorem about primes;
the four chains are conditional on machinery that does not exist in the
project; the chain's overall conditional status is unchanged — visibly,
since Brief 49's WS1 closure made the *parameter cluster* unconditional and
thereby isolated the analytic input as the chain's only remaining content.
No part of the linear sieve machine was implemented in this brief; no
distribution estimate was touched; the cost figures are estimates in the
route document's calibration, not commitments.
