# Math Atlas: Brief 36

**The clean denominator bound, step by step**

## Framing

Brief 35 Part B is carried over. Its route is fully specified and checked numerically. This brief splits it into five lemma-sized steps. Each step is **its own commit**. If a step stalls, commit what is proved, push, and report the exact remaining goal. Do not stop silently.

The payoff is larger than Brief 35 suggested. The new bound holds for **every** k ≥ 0, not only k ≥ 32, so the sieve now works at small x as well. That brings the all-x constant (Brief 30's 20000) within reach.

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way.

Notation: ℓ = log 2. H_odd(N) = Σ_{odd b ≤ N} 1/b. S(R) = Σ_{odd n ≤ R} τ(n)/n. c = 1 − ½ log 3 ≈ 0.45069. `sgHIccSum`, `sgHOddSum`, `sgH` and `sgOddUpto` are as in `DenominatorBounds.lean`.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-35-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
- `specs/math-atlas-brief-36.md`.

Freeze `FINGERPRINT_brief35.txt` if it is not already frozen.

## Step 1. Odd harmonic sum, uniform (own commit)

**`half_log_succ_add_c_le_sum_inv_odd`**: for every natural N ≥ 1,

½·log(N + 1) + (1 − ½ log 3) ≤ H_odd(N).

*Proof.* Keep b = 1 exactly. For odd b ≥ 3, use 1/b ≥ ½∫_b^{b+2} dt/t. These intervals cover [3, N + 1], since the largest odd b ≤ N has b + 2 ≥ N + 1. So H_odd(N) ≥ 1 + ½ log((N + 1)/3) for N ≥ 2. Equality holds at N = 2. Check N = 1 directly: 1 ≥ ½ log 2 + c.

*Alternative.* The file already has `sum_inv_odd_eq_harmonic_sub` and the Euler–Mascheroni bounds `eulerMascheroni_add_log_le_harmonic` and `harmonic_lt_eulerMascheroni_add_log_succ`. Either route is fine. Brief 34's `half_log_add_nine_sixteenth_le_sum_inv_odd` needs N ≥ 32; this step must hold for all N ≥ 1.

## Step 2. Weighted odd sum (own commit)

**`sum_odd_log_div_ge`**: for every natural R ≥ 3, with L = log R,

Σ_{odd a ≤ R} log(R/a)/a ≥ L²/4 + (1 − ½ log 3)·L + (log 3)²/4.

*Proof.*
- Keep a = 1, which contributes L.
- For odd a ≥ 3, compare with ½∫ of f(t) = log(R/t)/t.
- **The positive part is the Lean trick.** f is decreasing on [1, R] and negative beyond R. Use f⁺ = max(f, 0), which is antitone on [1, ∞), equal to f on [1, R], and 0 after.
- Substitute t = 2u + 1 and apply `AntitoneOn.integral_le_sum` to u ↦ f⁺(2u + 1) on [1, m + 1], where m is the number of odd a with 3 ≤ a ≤ R. This gives Σ_{odd 3 ≤ a ≤ R} f(a) ≥ ½∫_3^{2m+3} f⁺ ≥ ½∫_3^R f.
- Finally, ½∫_3^R log(R/t)/t dt = (L − log 3)²/4, by the fundamental theorem of calculus with antiderivative −½ log(R/t)².
- Expand L + (L − log 3)²/4.

The statement is false for R < 3, so do not try to cover that range.

## Step 3. Odd divisor sum with a linear term (own commit)

**`oddTauSum_ge_log_sq_div_eight_add_linear`**: for every natural R ≥ 1, with L = log R,

S(R) ≥ L²/8 + (9/20)·L + 7/20.

*Proof for R ≥ 3.*
- Start from S(R) = Σ_{odd a ≤ R} (1/a)·H_odd(⌊R/a⌋). Brief 33's `Hyperbola.lean` has the pair decomposition. Prove the one-line rearrangement if a direct form is missing.
- Step 1 applies, since ⌊R/a⌋ ≥ 1. Use log(⌊R/a⌋ + 1) ≥ log(R/a). This gives S(R) ≥ ½Σ_{odd a ≤ R} log(R/a)/a + c·H_odd(R).
- Apply Step 2 to the first term and Step 1 to the second. The result is L²/8 + c·L + (log 3)²/8 + c².
- Finish with rational bounds on log 3, for example 1.0986 ≤ log 3 ≤ 1.0987. These give c ≥ 9/20 and c² + (log 3)²/8 ≥ 0.3534 ≥ 7/20.

*Proof for R ∈ {1, 2}.* S(R) = 1, and the right-hand side is at most 0.73.

Reviewer check: this holds against the exact S(R) for every R < 3000, and at R = 2^27 it gives 52.6 against the exact 56.2.

## Step 4. Even part by induction, every k ≥ 0 (own commit)

**`sgHIccSum_two_pow_ge_quarter_log_sq_add`**: for every k ≥ 0, with L = k·ℓ,

sgHIccSum(2^k) ≥ L²/4 + L/2 + 2/5.

*Proof.* Use induction on k.
- **Base, k = 0:** sgHIccSum(1) = 1 ≥ 2/5.
- **Recurrence:** Brief 34's recurrence gives sgHIccSum(2^k) = sgHOddSum(2^k) + ½·sgHIccSum(2^{k−1}). This is `sgHIccSum_two_pow_eq_odd_add_half_pred`. Check what it says exactly and adapt.
- **Odd part:** sgHOddSum(2^k) ≥ S(2^k) uses τ(n)/n ≤ sgH(n) for odd n. Brief 34 has this inside `oddTau_lower_le_sgHOddSum_two_pow`. Extract the pointwise or sum version without the m ≥ 24 restriction.
- **Inductive step:** Step 3 plus the induction hypothesis give the bound with margins.
  - Coefficient of L: 9/20 − ℓ/4 + 1/4 − 1/2 ≈ 0.0267 > 0.
  - Constant: 7/20 + ℓ²/8 − ℓ/4 + 1/5 − 2/5 ≈ 0.0368 > 0.
  - Both need only ℓ ≤ 0.6932 and ℓ ≥ 0.6931.

There is no base computation at 2^32 and no tail. Brief 34's `sgHIccSum_two_pow32_base` is not needed.

**Corollary `truncatedSelbergDenominator_ge_log_sq_div_four`**: if 2^k ≤ z, then D(z, 2^k) ≥ (log 2^k)²/4 + (log 2^k)/2 + 2/5, for every k ≥ 0. Use the existing comparison D ≥ sgHIccSum from Brief 34's chain.

## Step 5. Instances (own commits)

Generalise Brief 35's interval package. Add `piSG_le_of_fixed_dyadic_interval_clean`, which takes the Step 4 bound: no 32 ≤ k, a ≥ 3 in place of a ≥ 99, and denominator D_k = (kℓ)²/4 + kℓ/2 + 2/5. Keep the same interval constant otherwise:

(bℓ)²/D_k + ((2^k)²(2kℓ + 1)⁵ + 2^k + 1)·(bℓ)²/2^a.

The monotonicity argument (main term largest at the top, error terms at the bottom) needs x ≥ e², so a ≥ 3.

The reviewer's covers, computed with exactly this constant, unpadded:

| Target | Pieces (k on [2^a, 2^b)) | Worst piece |
|---|---|---|
| **`piSG_le_40_of_two_pow128_le`** (required) | 42 on [128, 134), 45 on [134, 143), 49 on [143, 155), 51 on [155, 160); above 2^160 the existing 40 | 38.5 |
| **`piSG_le_48_of_two_pow99_le`** | 30 on [99, 107), 33 on [107, 118), 36 on [118, 128); above 2^128 the 40 | 47.7 |
| **Stretch: `piSG_le_200_of_two_le`** | x < 2^24: the trivial bound π_SG(x) ≤ x/2 + 1, which gives (½ + 1/x)·(log x)² ≤ 139 for e² ≤ x < 2^24, with x < e² checked directly; then 3 on [24, 30), 5 on [30, 41), 8 on [41, 62), 14 on [62, 99); above 2^99 the 80 | 184 |
| **Stretch: all-x ≤ 150** | x < 2^24 trivial (≤ 139); then 3 on [24, 27), 4 on [27, 32), 5 on [32, 39), 7 on [39, 51), 11 on [51, 75), 15 on [75, 99) | 150 (tight) |

The all-x bound sits alongside `piSG_le_20000_of_two_le`, which is unchanged. If 200 is out of reach, report the best constant proved. You may split pieces further to gain padding.

## Data (script only)

Extend `scripts/brief34_denominator.*` with a column comparing sgHIccSum(2^k) to L²/4 + L/2 + 2/5, for k ≤ 27.

## Documentation

Notebook: Steps 1–4 with their statements; the new (C, x₀) table; and the all-x constant if proved. Add Steps 1–3 to `docs/mathlib_readiness.md` if they are generic. Step 2 in particular is a reusable sum–integral comparison.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-34 stay identical; add brief-35.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statements of any existing `piSG_le_*` theorem.
5. No external code without a recorded licence check.

## Out of scope

- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- D ≥ (log R)²/3 (the p = 3 refinement).
- Asymptotic statements in Lean.
- The papers; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; fingerprints.

## Report

Status of each step with its commit hash; for any stalled step, the exact remaining goal; the proved (C, x₀) table; the audit; the tag `brief-36`.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
