# Siegel–Walfisz: a scouting survey (Brief 83)

Since Brief 82 the project's Chen endpoint for `2p + 1`
(`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`) and its
Bombieri–Vinogradov theorem (`bombieriVinogradov_of_siegelWalfisz`) assume one named
hypothesis, `siegelWalfisz_obligation`. This survey records what a proof of it would
need, against what the pinned mathlib and the project already have. It contains no Lean
and changes no status. Nothing here is new: the Siegel–Walfisz theorem is classical
(1935–36), and the route below is the textbook one.

Conventions. "GSM 203" is Koukoulopoulos, *The Distribution of Prime Numbers*, AMS
GSM 203, in the author's preliminary version (`tmp/koukoulopoulos.pdf`, gitignored).
Pages are book pages; the zero-based PDF index is the book page + 10. Every source claim
below was read at the page in this brief. Every mathlib claim names a file and
declaration in the pinned mathlib (`lean/lake-manifest.json`, mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), checked by reading the file and by `#check`.
Declarations in the `DirichletCharacter` namespace are named without it in §2.

## 1. The target

`lean/PsiQ2/SophieGermain/LowerBound/AnalyticObligations.lean` (Brief 48, frozen):

```lean
def siegelWalfisz_obligation : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      Nat.Coprime a q →
        |(primeCountAP x q a : ℝ) - logIntegral x / (Nat.totient q : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x))
```

**Fidelity.** GSM 203 Theorem 12.1 (p. 118) states: for `A > 0` there is an
*absolute* `c > 0` such that for `1 ⩽ q ⩽ (log x)^A` and `a ∈ (ℤ/qℤ)*`,
`π(x; q, a) = li(x)/φ(q) + O_A(x e^{−c√log x})`. The registration lets `c` depend on
`A`, takes `x` natural and `x ⩾ x₀`, so the printed statement implies it; this is the
comparison already recorded in Brief 67 (§22.1 item 4 of `sg_character_large_sieve.md`,
and §3.1 of `docs/STATUS.md`). The reviewer's audit separately compared it with
Montgomery–Vaughan Corollary 11.21 and found it implied; that source was not opened in
this brief. The book's constant is ineffective (§4, step 5), and nothing in the
registration claims effectivity.

## 2. What the pinned mathlib has

| file | declarations | what it gives toward Siegel–Walfisz |
|---|---|---|
| `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean` | `LFunction_eq_LSeries`, `differentiable_LFunction`, `differentiableAt_LFunction`, `LFunctionTrivChar_eq_mul_riemannZeta`, `LFunctionTrivChar_residue_one`, `IsPrimitive.completedLFunction_one_sub` (the functional equation), `rootNumber`, `continuousOn_neg_logDeriv_LFunction_of_nontriv` | the analytic continuation of `L(s, χ)` and the functional equation for primitive `χ` (the content of GSM 203 Theorem 11.1, p. 111) |
| `Mathlib/NumberTheory/LSeries/Nonvanishing.lean` | `LFunction_ne_zero_of_one_le_re`, `LFunction_apply_one_ne_zero`, `riemannZeta_ne_zero_of_one_le_re`, `norm_gaussSum_stdAddChar`, `norm_rootNumber`, `LFunction_eq_zero_iff_of_re_nonpos` | non-vanishing on the closed half-plane `Re s ⩾ 1`, with no quantitative distance from the line; `|τ(χ)| = √q` (used in Brief 83 for `gaussSumNormPrimitive_proved`) |
| `Mathlib/NumberTheory/LSeries/PrimesInAP.lean` | `Nat.infinite_setOfPred_prime_and_modEq`, `Nat.forall_exists_prime_gt_and_modEq`, `LSeries_residueClass_lower_bound` | Dirichlet's theorem (infinitely many primes in each coprime class), qualitative |
| `Mathlib/NumberTheory/LSeries/WeakPNT.lean` | `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`, `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`, `Nat.isEquivalent_card_prime_modEq`, `Chebyshev.isEquivalent_psi_id`, `Nat.isEquivalent_primeCounting` | the prime number theorem in progressions for **fixed** `q` (`θ(x; q, a)/x → 1/φ(q)`), with no error term and no uniformity in `q` |
| `Mathlib/NumberTheory/LSeries/WienerIkehara.lean` | `WienerIkehara.tendsto_sum_div`, `WienerIkehara.tendsto_sum_range_div` | the Wiener–Ikehara Tauberian theorem, the engine of `WeakPNT.lean`; Tauberian methods give no error term |
| `Mathlib/NumberTheory/LSeries/ZetaZeros.lean` | `mem_riemannZetaZeros`, `isDiscrete_riemannZetaZeros`, `IsCompact.inter_riemannZetaZeros_finite` | the zeros of `ζ` form a discrete set; no counting and no zero-free region |
| `Mathlib/NumberTheory/LSeries/SumCoeff.lean` | `LSeries_eq_mul_integral`, `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div` | partial summation between coefficient sums and `L`-series |
| `Mathlib/NumberTheory/DirichletCharacter/{Basic,Bounds,GaussSum,Orthogonality}.lean`, `Mathlib/NumberTheory/GaussSum.lean` | conductor and primitivity, `gaussSum_mulShift_of_isPrimitive`, orthogonality | the character algebra (already used in Briefs 61–63 and 76) |
| `Mathlib/Analysis/Complex/BorelCaratheodory.lean` | `Complex.borelCaratheodory`, `Complex.borelCaratheodory_zero` | the Borel–Carathéodory theorem (GSM 203 Lemma 8.5, p. 89) |
| `Mathlib/Analysis/Complex/JensenFormula.lean` | `MeromorphicOn.circleAverage_log_norm`, `AnalyticOnNhd.circleAverage_log_norm`, `AnalyticOnNhd.sum_divisor_le` | Jensen's formula, for counting zeros in a disk (GSM 203 Lemma 8.6(b), p. 90, uses a weak form) |
| `Mathlib/Analysis/Complex/PhragmenLindelof.lean`, `Mathlib/Analysis/Complex/Hadamard.lean` | `PhragmenLindelof.vertical_strip`, `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` | Phragmén–Lindelöf and the three-lines theorem, toward convexity bounds (GSM 203 Theorem 6.2, p. 66) |
| `Mathlib/Analysis/Complex/CauchyIntegral.lean` | `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` | Cauchy's theorem on rectangles, the base of contour shifting |

**What is missing**, checked by searching the pinned mathlib (no zero-free region,
Siegel, Landau–Page or Perron declarations exist):

- **any error term** in the prime number theorem, even for `q = 1`;
- **uniformity in `q`** of anything quantitative about `L(s, χ)`;
- **a zero-free region** for `ζ` or `L(s, χ)` to the left of `Re s = 1`;
- **bounds for `L(s, χ)` and `L′/L(s, χ)`** near `Re s = 1`, and a count of zeros of
  height `T`;
- **the exceptional real zero** (Landau's Theorem 12.5, Page's Corollary 12.7);
- **Siegel's theorem** (Theorems 12.9–12.10);
- **Perron's formula for Dirichlet series** and **the residue theorem on rectangles
  with poles** (contour shifting past `s = 1` and the zeros);
- **the explicit formula** for `ψ(x, χ)` (GSM 203 (11.5)).

## 3. What the project already has

- **Perron's lemma** (paper Lemma 23): `perron_lemma` and `perronMean_one_sub_half`
  (`lean/PsiQ2/Analytic/Perron.lean`, Brief 61): the truncated Perron kernel for one
  term, `‖perronMean y α T − 1_{y<1}‖ ⩽ 2 y^{−α}/max(1, T|log y|)`, the content of
  GSM 203 Lemma 7.1 (p. 71). Theorem 7.2 (the formula for a Dirichlet series) is not
  formalised.
- **Character machinery** (Briefs 61–63, 76): orthogonality at units, the
  primitive reduction and conductor reorganisation (`conductorReorganization_obligation`,
  proved), `characterLargeSieve_holds`, the twisted sums of `KFrameInterface.lean`, and
  `primeCharSum_small_of_siegelWalfisz` (the passage from Siegel–Walfisz to prime
  character sums, Brief 76).
- **Consequences of Siegel–Walfisz already derived** (paper Theorem 32):
  `pntLogPowerError_of_siegelWalfisz`, `moebius_sum_le_of_pnt`, and the partial
  summation `π ↔ θ ↔ ψ` in progressions (`primeInputForThm13_2_of_siegelWalfisz`,
  `MoebiusProgressions.lean`, Brief 67). The last is the template for step 6 below.
- **Elementary analytic infrastructure**: Chebyshev and Mertens bounds
  (`MertensTwoSided.lean`), `logIntegral` and `primeCountAP`
  (`AnalyticObligations.lean`), and the integral calculus of Briefs 78–80.

## 4. The mathematical route (GSM 203, chapters 5–8, 11, 12)

The book proves Theorem 12.1 by combining Theorem 12.4 with Siegel's Theorem 12.10
(p. 127). In order:

1. **Analytic continuation and functional equation** of `L(s, χ)` for primitive `χ`
   (Theorem 11.1, p. 111). *In mathlib* (`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`).
2. **Bounds** for `L^{(j)}(s, χ)` in `1/2 ⩽ σ ⩽ 2` (Lemma 11.2, p. 113), and
   **zeros and the log-derivative** (Lemma 11.4, p. 114): at most `O(log q(|t| + 1))`
   nontrivial zeros with `|γ − t| ⩽ 1`, and `L′/L(s, χ)` equals the sum over those zeros
   of `1/(s − ρ)` plus `O(log q(|t| + 2))`. The tools are Borel–Carathéodory (Lemma 8.5,
   p. 89) and Landau's lemma with a weak Jensen bound (Lemma 8.6, p. 90), following the
   `ζ` case (Lemma 8.2, p. 84). *Tools in mathlib; the applications are not.* This needs
   bounds for the Gamma factor near `Re s = 1` and in the left half-plane, uniformly in
   `q`.
3. **The zero-free region** (Theorem 12.3, p. 119): an absolute `c₁ > 0` such that
   `∏_{χ mod q} L(s, χ)` has at most one zero in `σ ⩾ 1 − c₁/log(q·max{1, |t|})`; if it
   exists it is real, simple, and belongs to a real non-principal `χ₁`. The proof
   (pp. 119–121) is the `3 + 4cos + cos 2` argument of Theorem 8.3 (p. 86), written
   through the distance function `D`, with Lemma 12.2 (p. 119, from Lemma 11.4) as the
   input, and a separate treatment of real zeros of real characters.
4. **The explicit formula** (Theorem 11.3, (11.5), p. 114): for `x ⩾ T ⩾ 2`,
   `ψ(x, χ) = 1_{χ = χ₀}x − Σ_{|γ|⩽T} x^ρ/ρ + O(x log²(xq)/T)`, by truncated Perron
   (Theorem 7.2, p. 71, from Lemma 7.1) and contour shifting, as for `ζ` in chapter 5.
   Then **Theorem 12.4** (p. 121): uniformly for `x ⩾ q ⩾ 3`, `(a, q) = 1`,
   `ψ(x; q, a) = x/φ(q) − χ₁(a)x^{β₁}/φ(q) + O(x e^{−c₂√log x})`, the middle term present
   only if the exceptional zero exists (orthogonality, (11.5), and Theorem 12.3, p. 122).
5. **The exceptional zero.** Landau's Theorem 12.5 (p. 123; the proof is left as an
   exercise, a modification of the end of the proof of Theorem 12.3), its corollaries
   12.6 and Page's 12.7 (pp. 123–124), Theorem 12.8 (p. 124:
   `L(1, χ) ≫ 1/(q^{1/2} log² q)`, effective), and **Siegel's theorem**: Theorem 12.9
   (p. 125, Goldfeld's argument, with at most one exceptional character) and
   Theorem 12.10 (p. 127): for `ε > 0` there is `c(ε) > 0`, not effectively computable,
   with `L(σ, χ) ≠ 0` for `σ > 1 − c(ε)q^{−ε}` and all real non-principal `χ` mod `q`.
   The book notes (p. 127) that Theorems 12.4 and 12.8 alone give Theorem 12.1 for
   `q ⩽ (log x)(log log x)^{−8}`; the full range `q ⩽ (log x)^A` needs Siegel.
6. **Assembly** (p. 127): Theorem 12.4 with Theorem 12.10 gives Theorem 12.1 for `ψ`;
   partial summation passes to `π(x; q, a)` against `li(x)/φ(q)`, the registered form.
   The ineffectivity of `c(ε)` passes to the constant `C`; in Lean this is only an
   existential, so it costs nothing formally.

## 5. External formalisations (for study only)

The PrimeNumberTheoremAnd project (github.com/AlexKontorovich/PrimeNumberTheoremAnd)
was read through its README, LICENSE, blueprint table of contents, introduction,
"third approach" chapter and source listing, in this brief (on 2026-12-24):

- **Licence**: Apache License, Version 2.0 (the LICENSE file).
- **Status**: the README says the repository is no longer developed and its content has
  been upstreamed into Mathlib and "Tau Ceti"; GitHub shows it archived. The pinned
  mathlib here does not contain a zero-free region or a Perron formula (§2), so whatever
  was upstreamed is not in this project's pin.
- **Zeta zero-free region**: the blueprint's chapter 5 (the Hoffstein–Lockhart section,
  and the "Strong PNT" section with Borel–Carathéodory and Blaschke-product lemmas)
  states a de la Vallée Poussin region for `ζ` and a strong prime number theorem
  `ψ(x) = x + O(x e^{−c√log x})`. Their completion status could not be confirmed from the
  text read; part of that page was read only in summary.
- **Perron and contour lemmas**: the blueprint lists residue calculus on rectangles,
  Perron's formula and Mellin transforms (chapter 4), and the source folder has
  `PerronFormula.lean`, `ResidueCalcOnRectangles.lean`, `Rectangle.lean`,
  `MellinCalculus.lean`; their status was not read.
- **Dirichlet `L`-functions**: nothing read covers zero-free regions for `L(s, χ)`
  uniform in `q`, exceptional zeros, Page or Siegel; the blueprint sections on progressions
  (3.4, 6.1) were not read.

Anything adapted from it would be adapted with attribution under Apache 2.0, as was
done for the Selberg sieve code. It is not a dependency, and mathlib is not bumped.

## 6. A proposed brief sequence

Sizes are rough line estimates by analogy with Briefs 77–82. Every brief keeps
`siegelWalfisz_obligation` open until the last, and states plainly that its results
are unconditional analytic lemmas that say nothing about primes by themselves.

| brief | deliverable | GSM 203 | size | main risk |
|---|---|---|---|---|
| SW1 | Perron's formula for Dirichlet series (Theorem 7.2) from `perron_lemma`; contour shifting on rectangles with poles (a residue lemma built on `integral_boundary_rect_eq_zero_of_differentiableOn`) | 7.1–7.2, ch. 5 | 1500–2500 | the residue lemma; PrimeNumberTheoremAnd's `ResidueCalcOnRectangles.lean` is a model to study |
| SW2 | Bounds for `L(s, χ)`, `L′/L` and the Gamma factor uniformly in `q`; zero counting and the partial-fraction formula (Lemmas 11.2, 11.4, 12.2), from Borel–Carathéodory and Jensen in mathlib | 8.2, 8.5, 8.6, 11.2, 11.4, 12.2 | 2500–4000 | **the hardest step**: uniform Gamma-factor and convexity bounds; split into SW2a (`L` and the Gamma factor) and SW2b (zeros and `L′/L`) |
| SW3 | The zero-free region with at most one exceptional real zero (Theorem 12.3), and Landau's Theorem 12.5 | 8.3, 12.3, 12.5 | 1500–2500 | the real-zero cases of the proof |
| SW4 | The explicit formula (Theorem 11.3) and Theorem 12.4 | 11.3, 12.4 | 2000–3000 | truncation errors uniform in `q` and `T` |
| SW5 | Theorem 12.8 and Siegel's theorem (12.9–12.10, Goldfeld's argument) | 12.8–12.10 | 1500–2500 | the second hardest step; split SW5a (12.8, effective) and SW5b (Siegel) |
| SW6 | Assembly: `siegelWalfisz_obligation` proved, through `ψ → θ → π` against `li(x)/φ(q)` | 12.1 | 800–1500 | none beyond bookkeeping; Brief 67's partial summation is the template |

Total: roughly 10,000–16,000 lines over six to eight briefs. A first brief could
instead start with SW2a or SW1, since they are independent; SW3 needs SW2, SW4 needs
SW1–SW3, SW5 needs SW2, and SW6 needs SW4 and SW5. Every step is a formalisation of
textbook material, and the end result would be a known theorem, with an ineffective
constant, formalised.
