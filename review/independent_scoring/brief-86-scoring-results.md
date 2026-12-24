# Brief 86: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `9135877`.

## Verdict

**Full marks.**
- Landau's lemma (Lemma 8.6(a)) is proved for analytic functions in general, with no hidden hypothesis.
- B3, B4 (with the free centre offset η, and the η = 1/10 case) and Lemma 12.2 are built for every character of every modulus.
- The two §42.4 corrections are made.

Stage B of the blueprint is complete. No status changes.

## Checks

| Check | Result |
|---|---|
| History linear from `0d76455`, no rewrites | yes |
| T0 (`e59a8dc`): spec and Brief 85 scoring, byte-identical, nothing else | yes (2 files) |
| Lean files changed | only `LandauLemma.lean`, `LFunctionZeros.lean`, the audit, the fingerprint and the check script; nothing frozen touched |
| `lake build` | OK, 18693 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5228 fingerprint entries (all 5192 unchanged); 0 broken links; "records check: latest brief 86, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date" |
| Baseline | 7 new HEADLINE lines and closures, all premises=[], standard axioms; no existing line changed; `siegelWalfisz_obligation` open |

## The statements, read in the source

- **`borelCaratheodory_deriv`.** f is differentiable on ball c R, Re f ≤ M there, f(c) = 0 and M > 0; then ‖f′(z)‖ ≤ 24M/R for ‖z − c‖ ≤ R/2. That is a better constant than the book's 32, reached through mathlib's `borelCaratheodory_zero` at radius 3R/4 and Cauchy's estimate.
- **`landau_lemma`.** The hypotheses are exactly:
  - g is `AnalyticOnNhd` on closedBall c (4R);
  - g(c) ≠ 0;
  - ‖g‖ ≤ e^M‖g(c)‖ on sphere c (4R);
  - M > 0.

  The conclusion holds for ‖z − c‖ ≤ R with g(z) ≠ 0. It bounds the distance from g′/g to Σᶠ divisor(ρ)/(z − ρ) over closedBall c (2R) by 12M/R, better than the book's 16. **No holomorphic logarithm and no zero-free sphere is assumed;** both are derived inside the proof.
- **`landau_zero_count`:** at most M/log 2 zeros with multiplicity, via mathlib's Jensen bound.
- **`lzeroFn`** is LFunctionTrivChar₁ q for χ = 1 and LFunction χ otherwise. The equality of its zeros and orders with those of L away from 1, and its non-vanishing at 1, are proved.
- **`lzero_count` and `lzero_logDeriv`:**
  - K is chosen before q, χ, η, t and s;
  - 0 < η ≤ 1/10;
  - the error is K(log(q(|t| + 2)) + log(1/η));
  - B4 is in the `LFunction` log-derivative form, with `if χ = 1 then 1/(s − 1)`;
  - the zeros are counted by the divisor of lzeroFn on closedBall (1 + η + it) (2/5).

  This is as specified.
- **`lzero_logDeriv_tenth`** gives error K·log(q(|t| + 2)). **`strip_mem_tenth_disc`** shows 9/10 ≤ σ ≤ 13/10 lies within 1/5 of 11/10 + it.
- **`lemma12_2`:**
  - it holds for 1 < σ ≤ 6/5 and any m′ : ℂ → ℝ with 0 ≤ m′ ≤ divisor;
  - the sum is a `finsum`, which has finite support because m′ is dominated by the divisor;
  - non-vanishing at s comes from σ > 1, not a hypothesis.
- **Evidence only.** For the quadratic character mod 5, mpmath gives |L′/L| = 0.77 at 1.1 + 14i, 0.87 at 0.95 + 14i and 0.78 at 1.05. These are small and consistent with no zeros in those discs.

## §43.3: why the disc and the range suffice for Theorem 12.3

I checked the argument. Theorem 12.3's proof uses σ = 1 + 1/(M·L_γ) with M large, so σ ≤ 6/5 once M·L_γ ≥ 5 (q ≥ 3 gives L_γ ≥ log 3). The configurations it uses are:
- Z = ∅ at height 2γ, for χ²;
- Z = {ρ}, {ρ, ρ} or {ρ, ρ̄} at height γ.

ρ lies within 2/5 of 11/10 + iγ, since 11/10 − β ≤ 1/10 + c₁/L_γ. ρ̄, in the real-character case with 0 < |γ| ≤ 1/(2M log q), is within (1/10 + o(1)) + 2|γ| ≤ 2/5. The {ρ, ρ} case takes m′ = 2 at a multiple zero, which is allowed by m′ ≤ divisor. The principal case at height 0 (−ζ′/ζ-type) is the χ = 1 branch. **Sound.**

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~95% | done |
| Derivative Borel–Carathéodory | ~80% | done |
| Dividing out and logarithm | ~60% | done (via `MeromorphicOn.extract_zeros_poles`) |
| Landau's lemma | ~55% | done |
| B3 | ~75% | done |
| B4 | ~50% | done |
| B5 | ~50% | done |
| Stall | ~30% | none |
| Lines | 1800–3500 | 884 (well below) |

I overestimated the difficulty. Mathlib's divisor and zero-extraction API did most of the dividing-out work.

## Notes for Brief 87 (Stage Z)

1. **Zeros are recorded as the divisor of lzeroFn.** Theorem 12.3 needs statements about zeros of `LFunction χ`. The bridging lemma (same zeros and orders away from 1) exists, so Z1 can be stated directly for `LFunction χ`. It should be.
2. **Theorem 12.3 is over ∏_χ L(s, χ) mod q, q ≥ 3.** The "at most one zero" clause concerns all characters mod q together, including the uniqueness of χ₁ (pp. 120–121, via D_σ(χ₁, χ₂) and the triangle inequality (12.7)). Brief 87 must state Z1 to include that uniqueness across characters. The plan's `Option (ExceptionalData q)` shape is right, provided the zero-freeness clause quantifies over every χ mod q.
3. **The 3 + 4cos θ + cos 2θ argument is written in the book through the distance function D_σ** (§12, (8.4)). A Lean route can use the classical inequality 3·Re(−L′/L(σ, χ₀)) + 4·Re(−L′/L(σ + iγ, χ)) + Re(−L′/L(σ + 2iγ, χ²)) ≥ 0, from the Dirichlet series on σ > 1 and nonnegativity of 3 + 4cos θ + cos 2θ. That is equivalent and likely simpler. Brief 87 may allow either.

## Paper

No change for this brief.
