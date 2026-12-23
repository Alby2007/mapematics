# The additive large sieve: audit, decisions, and the construction record

**Status**: the Brief 50 construction record, fixed to that brief's era.
Sections 1–4 are the
pre-proof audit fixed in Workstream 1: proof-strategy costing, the constant
decision, dependency positioning, and the exact statement shapes. The later
sections were appended as the brief completed its workstreams. The character
form this document positions for was machine-checked in Brief 52; the rolling
record of that continuation is `sg_character_large_sieve.md`.

**The frame, once, for the whole document**: the large sieve is an
unconditional inequality about exponential sums — finite algebra plus
one-variable calculus with no arithmetic input anywhere. It is **not** a
distribution estimate, proves nothing about primes in arithmetic progressions
by itself, and advances no Chen-type claim. It is infrastructure toward
infrastructure: the additive form feeds (in some future brief) the character
form, which feeds the bilinear estimates inside the proofs of the
distribution obligations. Nothing in this document or its companion Lean
modules may be read as progress on prime distribution per se.

Sources opened and read for this audit (never memory): [Jameson] G. J. O.
Jameson, *The large sieve* expository notes (maths.lancs.ac.uk/~jameson/lsv.pdf,
29 pp., retrieved and read at Lemma LS1.2 and Theorem LS1.1); [Harper] A. J.
Harper, Cambridge Part III *Elementary methods* notes, Lemma 5.5 / Theorem 5.4
(read at the Sobolev–Gallagher lemma); [ODIRL] the open course *Dirichlet
L-functions and primes in progressions*, lessons 12–13 (read at Gallagher's
estimate and at the character-form transfer Theorem 1.1 and bilinear Theorem
3.1 — noting for provenance that this course is AI-written, used here only as
a proof-shape source whose every step is independently verified against the
established literature, never as an authority); the project's own
`AnalyticObligations.lean`, `ChenMap.lean` at HEAD.

## 1. The proof-strategy costing, compilation-verified

### 1.1 The two routes

**Route (a) — the Gallagher calculus route** (Gallagher 1967, as exposed in
[Jameson] LS1 and [Harper] §5). The chain, verbatim from the opened sources:

1. *Midpoint Sobolev inequality* [Jameson Lemma LS1.2]: for `g`
   differentiable on `[a−h, a+h]`,
   `|g(a)| ≤ (1/2h)∫_{a−h}^{a+h}|g(t)|dt + (1/2)∫_{a−h}^{a+h}|g′(t)|dt`.
   Proof: integration by parts on the two half-intervals against the tent
   weight `ρ(t) = t−a+h` (left half) / `t−a−h` (right half), giving
   `∫ρg′ = 2h·g(a) − ∫g`, then `|ρ| ≤ h`. The midpoint is essential —
   [ODIRL] notes explicitly that an arbitrary point costs coefficient 1 in
   front of the derivative integral instead of 1/2.
2. *Gallagher's arc estimate*: apply the lemma to `g = |U|²` on disjoint arcs
   of length `δ` centered at the well-spaced points, using
   `|(|U|²)′| ≤ 2|U||U′|` — the factor 1/2 from the midpoint form is exactly
   what makes the cross-term coefficient come out as 1. Sum over arcs
   (disjoint on the circle, total measure ≤ the period), then Cauchy–Schwarz:
   `Σ_r|U(x_r)|² ≤ δ⁻¹∫|U|² + (∫|U|²·∫|U'|²)^{1/2}`.
3. *Centering and Parseval*: translate the frequency window to be centered,
   use periodicity to replace the arc integrals by full-circle integrals, and
   evaluate both circle integrals exactly by finite Fourier orthogonality:
   `∫₀¹|U|² = Σ|a_n|²`, `∫₀¹|U′|² = 4π²Σ(n−c)²|a_n|²`, bounded through the
   centering deviation. Delivered constant: `πN + δ⁻¹` in [Jameson]'s loose
   centering; `π(N−1) + δ⁻¹` with the exact half-integer center [ODIRL];
   see §2 for the integer-centered exact form this project proves.

**Route (b) — the duality/Hilbert-inequality route** (Montgomery–Vaughan
1973, as exposed in [Jameson] LS1): the large sieve constant is the squared
norm of the matrix `V = [e(n t_r)]`; the transpose norm is controlled through
the generalized Hilbert inequality — the cosecant kernel matrix
`h_{j,k} = cosec(π(λ_j − λ_k))` for `j ≠ k` has norm `≤ 1/δ` [Jameson
Proposition LS1.3]. This route delivers the sharp constant `N − 1 + δ⁻¹`
(the `−1` due to Selberg), but its proof of the Hilbert-inequality input is
itself a substantial piece of analysis — kernel estimates for the cosecant
family, cotangent monotonicity — several pages in [Jameson] and requiring
machinery (matrix norms, the Hilbert inequality) with no other use in this
project.

**Cost comparison, at the pin**:

| ingredient | route (a) | route (b) |
|---|---|---|
| finite algebra of trig sums | shared | shared |
| Farey spacing arithmetic | shared | shared |
| FTC for interval integrals | yes | no |
| integration by parts | yes (the tent weight) | no |
| Cauchy–Schwarz for integrals | yes — quadratic-form proof suffices (§1.2) | finite-dimensional only |
| circle/periodic integration | yes — mathlib has it exactly (§1.2) | no |
| matrix operator norms | no | yes — absent infrastructure |
| Hilbert inequality (cosec kernel) | no | yes — several pages, deep |
| prize | `πN + Q²`-shape | `N − 1 + Q²` sharp |

**Decision: route (a)**, on three grounds: every ingredient exists at the
pin or is elementary finite algebra (§1.2, compilation-verified); route (b)'s
only advantage is the sharp constant, which §2 shows is not load-bearing
downstream — and the spec puts Selberg/extremal sharpness explicitly out of
scope; route (b)'s matrix-norm and kernel infrastructure would be built for
a single use.

### 1.2 Compilation-verified ingredient inventory at the pin

Probed by compilation (`Probe50a/b/c.lean`, scratch, uncommitted) against the
exact mathlib pin `fc4f59e5` / Lean 4.36.0 — presence means the identifier
resolved with the printed signature; no proof attempts were made:

**Present, load-bearing**:
- `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` and the unprimed
  `integral_eq_sub_of_hasDerivAt` family — FTC for interval integrals, valid
  for ℂ-valued functions (NormedSpace ℝ ℂ).
- `intervalIntegral.integral_mul_deriv_eq_deriv_mul` /
  `integral_deriv_mul_eq_sub` — integration by parts, the exact shapes the
  tent-weight argument consumes.
- `Function.Periodic.intervalIntegral_add_eq : Periodic f T →
  ∫ x in t..t+T, f x = ∫ x in s..s+T, f x` — **the circle-integration
  invariance, exactly as WS4 needs it** — plus `Periodic.mul`, `.add`,
  `.const_mul` constructors and `intervalIntegral_add_eq_add` /
  `intervalIntegral_add_zsmul_eq` for splitting.
- `Complex.hasDerivAt_exp`, `Complex.deriv_exp`, `HasDerivAt.comp`,
  `HasDerivAt.const_mul`, `HasDerivAt.sum` — the differentiation chain for
  finite trigonometric sums.
- `Complex.exp_int_mul_two_pi_mul_I`, `Complex.exp_nat_mul_two_pi_mul_I`,
  `Complex.exp_two_pi_mul_I` — the integer periodicity of the exponential,
  the load-bearing arithmetic of the whole construction.
- `Complex.normSq` with `Complex.normSq_eq_norm_sq : normSq z = ‖z‖^2`,
  `normSq_pos`, `normSq_eq_zero` — the norm-squared bridge.
- `ContinuousOn.intervalIntegrable`, `Continuous.intervalIntegrable` —
  integrability of everything in sight (all integrands continuous).
- `intervalIntegral.integral_nonneg`, `integral_mono_on`,
  `integral_add_adjacent_intervals`, `integral_symm`,
  `norm_integral_le_integral_norm`, the linearity family — the real-valued
  integral algebra the quadratic-form Cauchy–Schwarz proof consumes.

**Absent or mismatched, with cost assessed**:
- No consumable Cauchy–Schwarz for interval integrals of continuous functions
  in a direct form (the Lp-space machinery exists but would require L²-space
  coercions far heavier than the use). **Costed sub-deliverable**: the
  quadratic-form proof — for real-valued continuous `f g` on `[a,b]`,
  `∫(f + t·g)² ≥ 0` for all real `t` expands by linearity to a quadratic in
  `t` whose discriminant must be nonpositive — pure algebra over the integral
  linearity/positivity ingredients above. Estimated small; no new machinery.
- `Complex.sq_abs` under that name (renamed in current mathlib); the normSq
  API covers the need.
- Some convenience names guessed in probing (`HasDerivAt.continuous`,
  `integral_mono_on_of_le`) are absent under those names; the available
  forms cover the uses.

**Verdict**: nothing load-bearing is absent. The one costed sub-deliverable
(quadratic-form Cauchy–Schwarz) is itself elementary and reusable.

## 2. The constant decision

### 2.1 The landscape, from the opened literature

[Jameson] Theorem LS1.1 states the sharp form: for `δ`-spaced points,
`Σ_r|f(t_r)|² ≤ (N − 1 + δ⁻¹)·Σ|x_n|²`, with the constant exact in general
(his example: `t_r = r/R`, `f = e(0) + e(Rt)` attains ratio `N − 1 + 1/δ`).
History as documented there: weaker constant Davenport–Halberstam 1966;
`N + δ⁻¹` Montgomery–Vaughan 1973; the `−1` Selberg. Gallagher's quick proof
delivers `πN + δ⁻¹` — the constant this brief's route can reach. The
project's obligation as written in `AnalyticObligations.lean` targets
`(N + Q²)` — which lies **between** what Gallagher's method delivers and the
sharp form: the exact outcome is unreachable by the in-scope method, so the
decision is genuinely forced to be **relaxed** or **sharp-or-nothing**.

### 2.2 How the large sieve is actually consumed downstream — the evidence

The consumption chain for Bombieri–Vinogradov-type arguments, as read at
[ODIRL] lesson 13 with each step verified against the classical pattern:

1. **The character-form amplification inherits the additive constant
   verbatim.** The Gauss-sum transfer ([ODIRL] Theorem 1.1, the classical
   argument of every textbook): primitive characters expand into additive
   characters with coefficients of modulus 1 after the `q/φ(q)` weighting,
   and squaring-and-summing turns the character mean-square into the additive
   mean-square over the Farey points. The same argument with Gallagher's
   additive constant yields `π(N−1) + Q²` where the sharp additive form
   yields `N−1+Q²` — **the `N`-coefficient passes through unchanged**;
   nothing in the amplification absorbs or improves it.
2. **The bilinear consumption absorbs it.** The form the distribution
   arguments actually consume is the bilinear-with-maximum estimate ([ODIRL]
   Theorem 3.1, the classical shape):
   `Σ_{q≤Q}(q/φ(q))Σ*max_u|ΣΣa_m b_n χ(mn)| ≪ √((M+Q²)(N+Q²))‖a‖‖b‖·log(2MN)`
   — an unspecified-constant estimate, because the truncated Perron kernel
   already costs a logarithm and the error terms absorb. In this consumption
   the difference between coefficient 1 and coefficient π inside the
   square root is a factor of at most `√π`, absorbed into the unspecified
   constant without trace.
3. **The regime.** In the BV-type arguments the large sieve is applied at
   `N` and `Q²` of comparable size (dyadic pieces near `x` and
   `Q² ≍ x·(log x)^{−2B}`), and every saving is by logarithmic powers —
   the final results are `≪ x·(log x)^{−A}` with ineffective-or-unspecified
   constants throughout. No step of any such argument inspects the `N`
   coefficient.

**Verdict: the constant in the `N` coefficient is not load-bearing
downstream.** It propagates verbatim through the character-form
amplification — so the relaxation must be recorded in the interface, never
hidden — but it is absorbed in every actual consumption, all of which is
unspecified-constant analysis with logarithmic savings.

### 2.3 The decision

**Relaxed.** The target is the explicit constant shape the Gallagher route
naturally delivers through the spec-mandated integer centering:

```
large_sieve_inequality : Σ ≤ (Q² + 2π·⌊N/2⌋)·Σ‖a n‖²     (primary, sharp per parity)
                         ≤ (π·N + Q²)·Σ‖a n‖²            (uniform interface form)
```

with `c₁ = π`, `c₂ = 1` the named constants. The floor form costs nothing —
it is what the integer-centering theorem's exact deviation bound `⌊N/2⌋`
delivers directly — and the uniform form is the clean interface for the
future amplification brief. **Sharp-or-nothing is rejected on the §2.2
evidence**: the exact constant is provably unreachable in scope and provably
unneeded downstream; re-scoping toward sharpness would spend the brief on
out-of-scope machinery for a prize nobody consumes.

**Consequence for the obligation** (recorded transparently, the spec's
sanction): `largeSieve_obligation` as written targets `(N + Q²)`. The WS4
deliverable will amend it to the relaxed uniform form `(π·N + Q²)`, with the
old form documented in place and in this document, and the theorem then
discharges the amended obligation exactly — the obligation converting from
Prop to inhabited theorem, the milestone the spec anticipates. The
alternative (keeping `(N+Q²)` and documenting divergence) was considered and
rejected: the obligation exists to be a faithful specification of downstream
need, and §2.2 shows the relaxed form is exactly that specification; keeping
a constant the literature itself reaches only through out-of-scope methods
would enshrine an artifact, not a need. **Deviation recorded at WS4 (mechanism only).** The amendment was
implemented *by addition*, not in place: `largeSieve_obligation` is left
bit-identical, and the amended obligation is the new declaration
`largeSieveUniform_obligation` (`LargeSieveBridge.lean`). Reason, found while
assembling: `largeSieve_obligation`'s type *and value* are pinned by the frozen
`FINGERPRINT_brief48.txt` / `FINGERPRINT_brief49.txt`, which `check.sh`
re-verifies in `--extended` mode, and the spec's WS5 freezes all earlier-track
files bit-identical; an in-place edit would have broken both. The decision's
substance — the relaxed form is the faithful downstream specification, and the
theorem discharges it exactly — is unchanged. The canonical `N + Q²` form
remains an unproved `Prop`, and its relation to the proved one is
machine-checked (`largeSieve_obligation_implies_uniform`: canonical ⇒
amended; the converse does not follow by comparing constants, since `πN > N`). The numerical comparison is recorded
here for all time: `N + Q²` (canonical, sharp-adjacent, out of scope) vs
`πN + Q²` (proved, sufficient downstream) vs the primary theorem's exact
`Q² + 2π⌊N/2⌋` (sharper than the interface form at every odd `N`, and equal
at even `N`).

## 3. The dependency positioning

Machine-checked inventory at HEAD: `largeSieve_obligation` occurs exactly
three times in the library — its definition in `AnalyticObligations.lean`,
the trivial identity evidence `(largeSieve_obligation → largeSieve_obligation)`
inside `map_obligations_exist` in `ChenMap.lean` (a tautology consumed by
nothing), and its axiom-audit line. **No theorem, structure, or hypothesis
anywhere in the project consumes it as input.** It is an enabler obligation:
machinery toward the distribution inputs (the engine inside the *proofs* of
the type-II and well-factorable obligations), never a direct hypothesis of
the Chen chain.

What this brief's theorem does and does not change in the map, precisely:

- **Does**: convert the amended `largeSieve_obligation` from an unproved Prop
  to an inhabited theorem (WS4 item 3). The map's trivial `id`-evidence
  remains correct and unchanged in shape.
- **Does not**: touch any other obligation, the L2 hypotheses, the
  distribution-input structures, or any conditional statement. The chain's
  conditional content is exactly as before — visibly, since nothing in the
  chain referenced the large sieve at all.
- **Positioning decision**: new modules go in a new directory
  `PsiQ2/Analytic/`, not under `SophieGermain/LowerBound/`. The large sieve
  is track-independent harmonic analysis — nothing in it mentions primes,
  Sophie Germain pairs, or the Chen architecture; placing it in the
  Sophie-Germain track would falsely suggest track-specificity. The
  connection to the Sophie Germain obligations is made only at the single
  amendment point of WS4, documented in both places.

## 4. The exact statement shapes, fixed before proof

Everything below is fixed as stated; implementation matches these shapes
exactly or the deviation is itself documented.

### 4.1 The circle exponential and the trigonometric sum

```lean
/-- e(x) = exp(2πi x), the circle exponential. -/
noncomputable def circleExp (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

/-- The trigonometric sum over the window Ico M (M+N). -/
noncomputable def trigSum (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), a n * circleExp (n * x)
```

matching the obligation's `e(hn/q)` shape, since `circleExp (n * (h/q))`
evaluates at `exp(2πi·hn/q)` — the coercion arithmetic verified at
implementation time. Note `n * x` is real multiplication with `n` cast.

### 4.2 WS2 — the finite-algebraic superstructure

1. **Farey spacing** — for `1 ≤ q, q' ≤ Q`, `h` coprime to `q`, `h'` coprime
   to `q'`, `h < q`, `h' < q'` (the project's exact Farey-index shape), with
   `(h:ℝ)/q ≠ h'/q'`: the circular distance satisfies
   `circDist (h/q) (h'/q') ≥ 1/Q²`. Proof shape: the linear distance has
   numerator `|h q' − h' q| ≥ 1` over `q q' ≤ Q²`; the wraparound complement
   `1 − |x − y|` has numerator `q q' − |h q' − h' q|`, also a positive integer
   since both fractions lie in `[0,1)` — the same integrality argument covers
   the wraparound case explicitly, as the spec demands, rather than ignoring
   it.
2. **The trig-sum algebra**: `‖trigSum‖²` as the finite double sum of
   `a n * conj(a m) * circleExp((n−m) x)`; termwise differentiability with
   `deriv (trigSum a M N) x = 2πi·Σ n·a n·circleExp(n x)` as a `HasDerivAt`
   package; conjugation `conj (trigSum a M N x) = trigSum (conj ∘ a) M N x`
   at negated frequencies — exact shapes fixed at implementation.
3. **The integer-centering theorem** — exactly as the spec mandates, four
   named conclusions. With `m₀ := M + N/2` (natural division):
   ```text
   theorem trigSum_centering :
     (i)   trigSum a M N x = circleExp (m₀ * x) *
             (∑ n ∈ Finset.Ico M (M+N), a n * circleExp ((n - m₀ : ℤ) * x))
     (ii)  ‖trigSum a M N x‖ = ‖the translated sum x‖
     (iii) Function.Periodic (the translated sum) 1
     (iv)  ∀ n ∈ Finset.Ico M (M+N), |n − m₀| ≤ N/2   (nat division, exact)
   ```
   The periodicity conclusion (iii) is where the integer hypothesis is
   load-bearing: `circleExp (m₀·1) = 1` requires `m₀ ∈ ℤ` — machine-checked
   through `Complex.exp_int_mul_two_pi_mul_I`, never assumed.
4. **Finite Fourier orthogonality and Parseval**:
   ```text
   circleOrthogonality : ∀ k : ℤ, k ≠ 0 → ∫ x in 0..1, circleExp (k * x) = 0
   circleOrthogonality_zero : ∫ x in 0..1, circleExp (0 * x) = 1
   parseval_trigSum : ∫ x in 0..1, ‖trigSum a M N x‖^2 =
     ∑ n ∈ Finset.Ico M (M+N), ‖a n‖^2
   parseval_deriv : ∫ x in 0..1, ‖deriv-translated x‖^2 =
     4π²·∑ n, (n − m₀)²·‖a n‖²     (real-valued assembly, exact constants)
   ```
   Orthogonality is FTC against the explicit antiderivative
   `circleExp(kx)/(2πik)` plus `Complex.exp_int_mul_two_pi_mul_I` — the exact
   calculus instance the spec demands be proved, never gestured at.

### 4.3 WS3 — the analytic core

```text
midpoint_sobolev : ∀ f ∈ C¹([x₀ − δ/2, x₀ + δ/2], ℂ),
  ‖f x₀‖ ≤ (1/δ) ∫_{x₀−δ/2}^{x₀+δ/2} ‖f‖ + (1/2) ∫_{x₀−δ/2}^{x₀+δ/2} ‖f'‖
```
constants exactly `1/δ` and `1/2` — the tent-weight integration by parts on
the two half-intervals, the midpoint essential. Zero arithmetic content: a
reusable piece of one-variable calculus, docstringed as such. Then the
specialization: `|(|U|²)'| ≤ 2‖U‖‖U'‖` for the trig sums, the arc-summed
cross term separated by the quadratic-form Cauchy–Schwarz of §1.2 into the
two Parseval pieces — the exact chain the assembly consumes, proved once.

### 4.4 WS4 — the assembly reduction

The circle comparison, machine-proved as the spec demands: the Farey arcs of
length `δ = 1/Q²` centered at the Farey points are pairwise disjoint as arcs
on the circle `ℝ/ℤ` (by §4.2.1 — note the spacing is `≥ 1/(qq') ≥ 1/Q²`, so
half-lengths `δ/2` never overlap). For a nonnegative continuous 1-periodic
integrand `F` and pairwise disjoint arcs, `Σ_r ∫_{arc_r} F ≤ ∫₀¹ F` —
transported through `Function.Periodic.intervalIntegral_add_eq` so that
**wraparound arcs contribute their full measure exactly once**: the arcs near
0 and 1 are handled by integrating each arc over its own real-interval
translate (every arc is contained in some `[t, t+1]` fundamental domain —
indeed in `[c, c+1]` with `c = t₁ − δ/2` as in [Jameson]'s proof), the
integrand being period-1 throughout. The failure mode this excludes:
treating the arcs as sub-intervals of `[0,1]` literally, which drops or
double-counts the wraparound mass. Final assembly:

```text
large_sieve_inequality : ∀ N Q M : ℕ, 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
  windowed support →
    Σ_{q≤Q} Σ_{h coprime} ‖trigSum a M N (h/q)‖²
      ≤ (Q² + 2π·(N/2 : ℕ)) · Σ_n ‖a n‖²    — primary exact form
      ≤ (π·N + Q²) · Σ_n ‖a n‖²             — uniform interface corollary
```

### 4.5 Checkpoint

Document complete; statement shapes fixed; strategy (a) and constant
(relaxed, `c₁ = π`) decided; positioning (`PsiQ2/Analytic/`) decided;
ingredient inventory compilation-verified with exactly one costed
sub-deliverable (quadratic-form Cauchy–Schwarz). Lean work begins in WS2.

## 5. Construction record (appended as workstreams complete)

### 5.1 WS2 — the finite-algebraic superstructure (complete)

Machine-checked, unconditional, in `lean/PsiQ2/Analytic/`:

- `CircleExp.lean` — the circle exponential `e(x) = exp(2πix)`: algebra,
  periodicity, continuity (registered for `fun_prop`).
- `FareySpacing.lean` — circular spacing of distinct Farey fractions of
  denominator at most `Q` is at least `1/Q²`, including the wraparound case.
- `TrigSum.lean` — `trigSum` / `translatedTrigSum`; the centering `m₀ = M + N/2`
  (natural division) with its factorization and norm invariance; periodicity;
  termwise differentiation; continuity; the frequency-deviation bound
  `|n − m₀| ≤ ⌊N/2⌋` (`centerFreq_deviation`).
- `CircleIntegral.lean` — orthogonality by the fundamental theorem of calculus
  against an explicit antiderivative; shift-general Parseval
  (`parseval_shifted`) and its plain/translated instances; the derivative of a
  translated sum is a shifted sum with slope-weighted coefficients;
  `parseval_deriv_translated` (derivative energy
  `= 4π² · Σ freq² ‖aₙ‖²`); and the capstone `freq_deviation_real` and
  `freq_energy_le` — the weighted energy is at most `⌊N/2⌋²` times the plain
  energy.

Construction note: the bridge between the integer deviation bound and its real
cast failed repeatedly under `exact_mod_cast` because integer subtraction of
coerced naturals elaborates through `Int.subNatNat`. The resolution that
worked: prove the integer statement with `omega`, `generalize` the subtraction
term to an opaque integer, then cross to `ℝ` with `Int.cast_abs`,
`Int.cast_le` and `Int.cast_natCast`.

### 5.2 WS3 — the analytic core (complete)

Unconditional, standard axioms, in `lean/PsiQ2/Analytic/`.

`MidpointSobolev.lean`:

- `tent_parts` — integration by parts against the tent weight `t ↦ t − c` on
  one subinterval, for `ℂ`-valued `f` with a continuous derivative.
- `tent_norm_le` — `‖∫ (t − c) f'‖ ≤ h ∫ ‖f'‖` when `|t − c| ≤ h`.
- `midpoint_sobolev` — `‖f x₀‖ ≤ (1/δ) ∫ ‖f‖ + (1/2) ∫ ‖f'‖` over
  `[x₀ − δ/2, x₀ + δ/2]`, constants exactly as the audit fixed them. The proof
  is the identity `δ · f x₀ = ∫ f + ∫ (t − a) f' + ∫ (t − b) f'` from the two
  half-interval integrations by parts, then norms.

`GallagherChain.lean` — the specialization, the exact chain the assembly consumes:

- `sobolev_normsq` — `‖U x₀‖² ≤ (1/δ) ∫ ‖U‖² + ∫ ‖U‖‖U'‖` for any `C¹`
  `U : ℝ → ℂ`, from `midpoint_sobolev` applied to `‖U‖²` with
  `|(‖U‖²)'| ≤ 2‖U‖‖U'‖` (`HasDerivAt.norm_sq` and `abs_real_inner_le_norm`);
  the midpoint form's `1/2` is what makes the cross-term coefficient `1`.
- `integral_mul_sq_le` — Cauchy–Schwarz for integrals by the discriminant of
  the nonnegative quadratic `t ↦ ∫ (f + t g)²` (`discrim_le_zero`), the
  quadratic-form route costed in §1.2.
- `cross_term_bound` — for the translated sum `U`,
  `∫₀¹ ‖U‖‖U'‖ ≤ 2π⌊N/2⌋ · Σ‖aₙ‖²`, from the two Parseval identities and
  `freq_energy_le`.

What WS4 consumes: sum `sobolev_normsq` over the disjoint arcs, bound the arc
integrals by the circle integrals, then apply `cross_term_bound` and
`parseval_translated` to reach `Q² + 2π⌊N/2⌋`.

### 5.3 WS4 — the assembly (complete)

Unconditional, standard axioms.

`ArcSum.lean` — **the circle comparison, with wraparound explicit**:

- `arc_integral_reduce` — each centred arc `[p − δ/2, p + δ/2]` is replaced, by
  a shift of one period when its start is negative (`arc_integral_shift`), by
  an arc `[f, f + δ]` with `f ∈ [0, 1)` (`reducedStart`). The wraparound step
  is this explicit shift, named.
- `reduced_separation` — circular separation `δ ≤ circDist01 p p'` yields both
  the real-line gap `δ ≤ |f − f'|` and the wraparound gap `|f − f'| ≤ 1 − δ`
  for the reduced starts.
- `gap_sum_le` — arcs starting at `δ`-separated points of `[m, b − δ]` sum to
  at most `∫_m^b G` (induction on the maximal start, telescoping adjacent
  intervals).
- `arc_sum_le_circle` — assembly: `Σ_i ∫_{arc_i} G ≤ ∫₀¹ G` for nonnegative
  continuous 1-periodic `G`, taking `m` the least reduced start and the window
  `[m, m + 1]`, then `Function.Periodic.intervalIntegral_add_eq` to `[0, 1]`.
  Wraparound mass is counted once, through the window.

`LargeSieve.lean`:

- `farey_pair_eq` — equal reduced fractions have equal numerator and
  denominator (so distinct index pairs are distinct points).
- `farey_term_eq` — the obligation's additive sum at `h/q` is the translated
  trigonometric sum at `h/q`, in norm.
- **`large_sieve_inequality`** — for `N, Q ≥ 1` and any `a : ℕ → ℂ` supported in
  `[M, M + N)`: the Farey sum is at most `(Q² + 2π⌊N/2⌋) · Σ‖aₙ‖²`.
- **`large_sieve_inequality_uniform`** — the same at `(πN + Q²)`, since
  `2⌊N/2⌋ ≤ N`.

`LargeSieveBridge.lean` — the single connection to the obligation catalogue:

- `largeSieveUniform_obligation` — the amended obligation, shape of
  `largeSieve_obligation` with constant `π N + Q²`.
- `largeSieveUniform_holds` — **proved**: the amended obligation converts from a
  `Prop` to an inhabited theorem.
- `largeSieve_obligation_implies_uniform` — the canonical `N + Q²` obligation is
  strictly stronger and implies the amended one. It remains unproved.

The statement carries the hypothesis `1 ≤ N` (audited shape) although the
primary theorem does not use it; and the support hypothesis `a n = 0` off the
window, although both sides only read `a` on the window. Both are kept so the
interface matches the obligation exactly.

## 6. The downstream-consumption note

What it takes to consume `large_sieve_inequality_uniform` as actually proved in
the eventual character-form large sieve and the distribution arguments.

### 6.1 The interface as proved

- **Window form.** `a : ℕ → ℂ` supported in `Finset.Ico M (M + N)`; `N, Q ≥ 1`;
  the window start `M` is arbitrary (the integer centering absorbs it).
- **Moduli.** The left side runs over *all* `q ∈ [1, Q]` and all reduced
  residues `h mod q` — `h ∈ range q`, `Nat.Coprime h q` — not over primitive
  characters or restricted moduli. `q = 1` contributes the single point `h = 0`.
- **Uniformity.** The constant depends only on `N` and `Q`; no dependence on
  `M`, on `a`, or on arithmetic properties. Constants as proved: primary
  `Q² + 2π⌊N/2⌋`, uniform `πN + Q²`, both explicit.
- **Real/complex.** Complex coefficients; no positivity or realness is assumed.

### 6.2 The amplification path to the character form

The standard route, with what exists in the project and what does not:

1. For a *primitive* Dirichlet character `χ` modulo `q`, the Gauss-sum identity
   `χ(n) τ(χ̄) = Σ_{h mod q}^* χ̄(h) e(hn/q)` expresses the multiplicative sum
   `Σ aₙ χ(n)` through the additive sums `S(h/q)` the theorem bounds, with
   `|τ(χ)|² = q`. Mathlib has `gaussSum`, `gaussSum_mulShift`,
   `gaussSum_mul_gaussSum_eq_card` and `DirichletCharacter` Gauss-sum material
   (`Mathlib/NumberTheory/GaussSum.lean`, `.../DirichletCharacter/GaussSum.lean`);
   the primitive-character norm `|τ(χ)|² = q` in exactly the needed form must
   be checked at use.
2. Enlargement and orthogonality bound `Σ_{χ mod q primitive} |Σ aₙ χ(n)|²`
   by `(φ(q)/q) Σ_h^* |S(h/q)|²`: enlarge the primitive sum to all characters
   (non-negative terms), then character orthogonality over all characters —
   an exact equality — collapses the double sum. **No Cauchy–Schwarz enters
   the transfer**; this step was misdescribed as "Cauchy–Schwarz over `h`"
   until the Brief-51 transfer audit corrected it
   (`docs/sg_character_large_sieve.md` §2.2–2.3, where the full mechanism is
   written out). Orthogonality lives at
   `Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean`.
3. Summing over `q ≤ Q` with the weight `q/φ(q)` gives
   `Σ_q (q/φ(q)) Σ*_{χ mod q} |Σ aₙ χ(n)|² ≤ (constant) · Σ|aₙ|²` — the
   character-form large sieve.

### 6.3 Gaps between what is proved and what the amplification consumes

1. **Primitive versus all characters.** The theorem is stated for all moduli
   and reduced residues, which is what the Gauss-sum route consumes for
   primitive characters; the reduction from imprimitive characters to their
   conductor is a separate bookkeeping step, not in this brief.
2. **The weights `q/φ(q)`** and the passage from the sum over `h` to the sum
   over characters are not in the library; they are the substance of the
   amplification brief.
3. **Coefficient range.** Distribution arguments use coefficients on `n ≤ N`;
   this is the window `M = 0` (or `M = 1`, length `N`), directly an instance.
4. **No gap in the additive statement itself:** the theorem is exactly the
   inequality the amplification starts from.

### 6.4 Does the relaxed constant propagate harmlessly?

The amplification is *linear* in the constant: the additive constant carries
through steps 1–3 verbatim, so the character form inherits `πN + Q²` (or the
primary `Q² + 2π⌊N/2⌋`) in place of `N + Q²`. That loses a factor of at most
`π` in the `N` term and nothing in the `Q²` term. Whether that is harmless in
the Bombieri–Vinogradov-type arguments depends on how they consume it:
the evidence recorded in §2.2 — read from the literature the project's
obligations are anchored on — is that those arguments use the large sieve in
the shape `≪ (N + Q²)` with an absolute implied constant, and balance the two
terms by choosing `Q` as a power of `N` up to logarithms; a constant factor
of `π` is then absorbed into the implied constant and moves no exponent. This
is evidence from the opened literature, not a machine-checked consequence: no
BV-type argument exists in the project to run the proof through, and the
claim "harmless" is therefore a documented expectation, not a theorem.

### 6.5 What this brief does and does not change in the Chen chain

It adds an unconditional inequality about finite exponential sums, with no
arithmetic content beyond the coprimality of Farey fractions. It is **not** a
distribution estimate, proves nothing about primes in arithmetic progressions
by itself, and no hypothesis of the Chen chain consumed the large sieve to
begin with (§3). The chain's conditional status is exactly what it was.
