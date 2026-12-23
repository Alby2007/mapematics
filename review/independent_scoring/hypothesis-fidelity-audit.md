# Hypothesis-fidelity audit of the Chen endpoint

Reviewer audit, 2026-12-23, at `master` = `0edc392` (Brief 76).

## Scope

The endpoint is

```
exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz
  (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
  ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

The question is whether either premise could be stronger than any published theorem. If one were false, the endpoint would be vacuous. That is the one way a conditional input could pass for something it is not. The kernel and the obligation audit already rule out the other ways:
- The obligation baseline shows premises exactly [linearSieve_obligation, siegelWalfisz_obligation], with `other=[]` and the standard axioms.
- check.sh fails if a closure gains an unjustified assumption.
- Every intermediate obligation in the closure (switchedDistribution, smallConductorInput, corollary13_4, theorem13_2, primeInputForThm13_2, pntLogPowerError) appears only as a proved statement.
- The convolution BV inequality and everything else between the premises and the conclusion is kernel-checked, so it was not re-derived here.

**The conclusion.** `IsAlmostPrime 2 n` is `n ≠ 0 ∧ n.primeFactorsList.length ≤ 2`, that is Ω(n) ≤ 2, and "∀ P₀, ∃ p > P₀" is infinitude. So the statement says what the paper says.

**Sources.** No primary monograph was opened, because Friedlander–Iwaniec, Halberstam–Richert, Iwaniec (1980) and Montgomery–Vaughan were not available. The statements below come from published secondary sources that quote them, read online. That limitation is recorded at the end.

## 1. `linearSieve_obligation`

### The registered statement (`LinearSieve.lean`)

For every family indexed by x : ℕ:
- weights a_x(n) ≥ 0 on [1, N(x)];
- P(x) a finite set of primes, each at most y(x);
- δ independent of x, with 0 ≤ δ(p) < 1 on P(x);
- C ≥ 0;
- **(Ax2)** for all 3/2 ≤ y₁ ≤ y₂: ∏_{p∈P(x), y₁<p≤y₂} (1 − δ(p))⁻¹ ≤ (1 + C/log y₁)·log y₂/log y₁;
- y → ∞ and X → ∞;
- eventually y^u ≤ X;
- **(Ax3)** for every A > 0, eventually Σ_{S⊆P(x), ∏S ≤ y^u} |A_{∏S} − X·∏_S δ| ≤ X/(log X)^A, where A_d is the sum of a_x(n) over n ∈ [1, N] with d ∣ n.

The conclusion: for every η > 0, eventually
- the sifted sum S is at least X·V·(2e^γ f₀(u) − η) if 2 ≤ u ≤ 6;
- S is at most X·V·(2e^γ F₀(u) + η) if 1 ≤ u ≤ 5;

where V = ∏_{p∈P(x)}(1 − δ(p)).

### The published theorem

Kumchev and Tolev state the Rosser–Iwaniec linear sieve, attributing it to Iwaniec, in *An invitation to additive prime number theory* (Serdica Math. J. 31 (2005); arXiv math/0412220, §4.2).

The setting:
- A is sifted by a set of primes 𝒫, and P(z) is the product of the p ∈ 𝒫 below z;
- |A_d| = Xω(d)/d + r(d);
- κ = 1 density condition (4.15): ∏_{w₁≤p<w₂} (1 − ω(p)/p)⁻¹ ≤ (log w₂/log w₁)(1 + K/log w₁) for 2 ≤ w₁ < w₂;
- (4.16): 0 < ω(p) < p for p ∈ 𝒫, and ω(p) = 0 otherwise.

There are sieve weights λ± with |λ±| ≤ 1, supported on squarefree d < y, sandwiching Σ_{d∣n} μ(d). With R = Σ_{d∣P(z), d<y} |r(d)| and s = log y/log z:

S(A, z) ≤ XV(z)(F(s) + O((log y)^{−1/3})) + R for s ≥ 1,

S(A, z) ≥ XV(z)(f(s) + O((log y)^{−1/3})) − R for s ≥ 2.

The bound of the main terms M± = Σ λ±(d)ω(d)/d involves ω, z and y only, not the sequence. Here F and f are the continuous solutions of the delay-differential system.

The same theorem appears in the form needed here, with a one-sided condition with constant L, the remainder over squarefree d ≤ D, and s ≥ 1, as Lemma 14 of arXiv 1811.03008 (citing Friedlander–Iwaniec, *Opera de Cribro*, chs. 11–12). There the error is O((log D)^{−1/6}). Other recent papers state it with O((log D)^{−1/3}) (e.g. arXiv 2606.05224, Lemma 2.3).

### The registered statement is implied

Apply the theorem for each x with 𝒫 = P(x), ω(p)/p = δ(p) on P(x) and 0 elsewhere, level y_level = y(x)^u, and z = y(x) + ½. Then P(z) = ∏P(x). The derivation:

1. **Sequence-independence and uniformity.** S ≤ X·M⁺ + Σλ⁺ r_d uses only a_n ≥ 0 and the sandwich property, so real nonnegative weights are covered. The O-term bounds M±/V and depends only on K. One K = C serves every x, so "eventually" along the family is exactly what the theorem gives. This settles Brief 74's question about what the o(1) is uniform in: the uniformity is in the weights, not in the sequence.
2. **The density condition.** (Ax2) for y₁ ≥ 3/2 contains (4.15) for w₁ ≥ 2; the difference between open and closed endpoints is harmless because (Ax2) holds for all y₁.
3. **Primes with δ(p) = 0 in P(x).** (4.16) needs ω(p) > 0. Move such p out of 𝒫:
   - for the upper bound, S(P) ≤ S(P′);
   - for the lower bound, S(P) ≥ S(P′) − Σ A_p, and A_p = r_p is already in the remainder sum.

   V is unchanged, and the remainder at most doubles.
4. **z slightly above y.** With z = y + ½, s′ = u·log y/log(y + ½) → u from below. F and f are continuous, so the change is absorbed by η.
   - At u = 2, s′ may fall below 2. But f(2) = 0, so the lower bound reads X·V·(−η) ≤ S, which is trivially true.
   - At u = 1, s′ may fall below 1. There, sift only to z₀ = y^u: S(A, z) ≤ S(A, z₀), and V(z₀)/V(z) ≤ (log z/log z₀)(1 + K/log z₀), with sF(s) = 2e^γ for s ≤ 3. This gives XV(z)·2e^γ/s′·(1 + o(1)), the same bound.
5. **The remainder.** R is over d ∣ P(z) with d < y^u; (Ax3) sums |r_d| over d = ∏S ≤ y^u, a superset. With A = 2: V ≥ c_C/log y by (Ax2) taken from 3/2 to y, and log y ≤ (log X)/u because y^u ≤ X. So R/(XV) ≤ C′(log X)/(log X)² → 0.
6. **F and f.** Brief 73's `sieveF0` and `sieveSmallF0` are continuous on (0, ∞) and satisfy the system with the initial segments sF = 2e^γ on [1, 3] and sf = 0 on (0, 2] (after the factor 2e^γ). The solution is unique by stepping (FTC on [3, 5] from [2, 4], and on [2, 4] from [1, 3]), so on the registered ranges they are the published F and f. Uniqueness is not formalised; Brief 74 recorded that gap. It is elementary, and nothing downstream depends on it.

**Verdict: faithful, and true.** Every hypothesis of the registration is the published hypothesis or stronger, and every conclusion is the published one or weaker. Steps 3–5 are short paper reductions, recorded here; they are not formalised.

## 2. `siegelWalfisz_obligation`

### The registered statement (`AnalyticObligations.lean`)

For every A > 0 there are C, c > 0 and x₀ such that for every natural x ≥ x₀, every 1 ≤ q ≤ (log x)^A and every a coprime to q,

|π(x; q, a) − li(x)/φ(q)| ≤ C·x·exp(−c√log x),

where `primeCountAP x q a` counts the primes p ≤ x with p ≡ a (mod q), and `logIntegral x` = ∫₂^x dt/log t.

### The published theorem

Montgomery–Vaughan, *Multiplicative Number Theory I*, Corollary 11.21, as quoted by MathWorld: for every fixed A > 0, uniformly for q ≤ (log x)^A and (a, q) = 1, π(x; q, a) = Li(x)/φ(q) + O_A(x·e^{−c√log x}). There, **c > 0 is absolute** and the implied constant depends on A, ineffectively. The same form, with c = C_A depending on A, is Theorem 3.1 of arXiv 1110.6624. Koukoulopoulos's Theorem 12.1, which the project used at registration, is of the same shape.

### The registered statement is implied

- c may depend on A in the registration, where it is absolute in MV, so the registration is weaker.
- x is restricted to naturals, and a to any natural coprime to q; π counts by class.
- li from 2 matches Li in MV and in 1110.6624. Any other normalisation of li differs by a constant, absorbed in C.

**Verdict: faithful, and true.**

## 3. Residual risk and recommendations

1. **Sources.** The comparison rests on secondary statements: Kumchev–Tolev §4.2, arXiv 1811.03008 Lemma 14, MathWorld/MV Cor. 11.21, and arXiv 1110.6624. They agree with one another and with the standard literature. The residual risk is that the primary statement has a hypothesis the secondaries omit. I judge this low: the one-sided κ = 1 condition and the ranges s ≥ 1 and s ≥ 2 are the textbook form. When anyone has Friedlander–Iwaniec Theorem 11.13 or Iwaniec (1980, Acta Arith. 36) to hand, a ten-minute comparison would close it.
2. **Records.** Add to §31.2 of `docs/sg_character_large_sieve.md` (in the next brief's T0, or as a records commit) a pointer to this audit, naming the four sources and stating that reductions 3–5 of §1 are paper arguments. Neither registration needs correcting.
3. **Paper.** The paragraph after Hypothesis (LS) says the registration is a reading the printed statement implies. It could add that Iwaniec's theorem, in the form stated by Kumchev and Tolev, implies it. That needs one reference to be added; it is optional.
4. **Task 2 (the convolution theorem).** No independent re-derivation is needed. It is kernel-checked with no premises, and its statement was matched against the reviewer's paper estimates at the Brief 76 scoring.
