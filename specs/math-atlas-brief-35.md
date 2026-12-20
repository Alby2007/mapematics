# Math Atlas: Brief 35

**Cheap instances and the clean (log R)²/4: C ≤ 40 at 2^128**

## Framing

Brief 34 proved the general lemma `piSG_le_of_denominator_bound`, together with D(z, 2^k) ≥ (log 2^k)²/4 − log 2^k for k ≥ 32. It then instantiated them at 2^512 (C = 24) and 2^1024 (C = 20).

This brief is small and has two parts:

- **Part A.** Use the existing lemmas at lower thresholds. This needs no new mathematics.
- **Part B.** Remove the −log R term. That is what reaches C ≤ 40 at 2^128.

The reviewer optimised the dyadic exponent k for each threshold, using the proved error R²(2 log R + 1)⁵ and height z + 1, with no padding. The best constants are:

| x ≥ | proved D ≥ L²/4 − L, k ≥ 32 | clean D ≥ L²/4, k ≥ 30 | D ≥ L²/3 |
|---|---|---|---|
| 2^99 | 73.0 (k = 32) | 44.8 (k = 30) | 33.9 (k = 30) |
| 2^128 | 42.4 (k = 43) | 36.9 (k = 43) | 28.0 (k = 43) |
| 2^160 | 35.6 (k = 57) | 32.1 (k = 57) | 24.2 (k = 57) |
| 2^256 | 27.1 (k = 102) | 25.6 (k = 102) | 19.3 (k = 102) |

Here L = log R and R = 2^k. Report what you actually prove.

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-34-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
- `specs/math-atlas-brief-35.md`.

Freeze `FINGERPRINT_brief34.txt` if it is not already frozen.

Notebook: the sentence near line 925 still calls 40 "the explicit uniform constant". Replace it with a pointer to the (C, x₀) table. In that table, mark Brief 33's 2^8192 entry as superseded by `piSG_le_20_of_two_pow1024_le`.

## Part A. Instances of the existing lemma (formal; `SophieGermain/ThresholdBounds.lean`)

Use `piSG_le_of_denominator_bound` with `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`. Nothing else is needed.

| Endpoint | Statement | Reviewer's unpadded value |
|---|---|---|
| `piSG_le_80_of_two_pow99_le` | x ≥ 2^99 ⟹ π_SG(x) ≤ 80·x/(log x)² | 73.0 at k = 32 |
| `piSG_le_40_of_two_pow160_le` | x ≥ 2^160 ⟹ π_SG(x) ≤ 40·x/(log x)² | 35.6 |
| `piSG_le_30_of_two_pow256_le` | x ≥ 2^256 ⟹ π_SG(x) ≤ 30·x/(log x)² | 27.1 |

At 2^99 the bound needs k ≥ 32, so k = ⌊log₂ x⌋/3 or similar, rounded so that k ≥ 32 holds for every x ≥ 2^99. The margin there is about 9%. If the error bookkeeping eats it, report the best C proved.

`piSG_le_80_of_two_pow99_le` sits alongside Brief 30's `piSG_le_8000_of_two_pow99_le`. Do not touch the old one.

## Part B. The clean (log R)²/4 (formal, main work; `SophieGermain/DenominatorBounds.lean`)

**Why it is true.** The Dirichlet series of the odd τ(n)/n is ζ(s)²(1 − 2^{−s})². Its expansion at s = 1 gives

Σ_{odd n ≤ R} τ(n)/n = (log R)²/8 + ((γ + log 2)/2)·log R + O(1),

with (γ + log 2)/2 ≈ 0.635. The reviewer's data for every R ≤ 2^27 show:

- Σ_{odd n ≤ R} τ(n)/n ≥ (log R)²/8 + (log R)/2, with no exceptions;
- (S(R) − (log R)²/8)/log R ≥ 0.663 for 1000 ≤ R ≤ 2^27, decreasing slowly towards 0.635.

Feed S(R) ≥ L²/8 + L/2 into the even-part recurrence Σ h ≥ Σ_j 2^{−j} S(R/2^j) from Brief 34. The shifts cost (log 2)/2·L, and the linear term more than pays for it:

Σ_j 2^{−j}[(L − jℓ)²/8 + (L − jℓ)/2] = L²/4 + (1 − ℓ/2)L − ℓ + 3ℓ²/4, where ℓ = log 2.

So the clean form follows with room to spare, about 0.65·L.

Targets:

1. **`oddTauSum_ge_log_sq_div_eight_add_half_log`**: Σ_{odd n ≤ R} τ(n)/n ≥ (log R)²/8 + (log R)/2 for R ≥ R₀. Record R₀; R₀ = 2^24 (as in Brief 34) is fine. The extra linear term comes from keeping the lower-order part of the odd harmonic sum, Σ_{odd b ≤ y} 1/b ≥ ½ log y + c with explicit c > 0, which Brief 34 discarded.
2. **`truncatedSelbergDenominator_ge_log_sq_div_four`**: 2^k ≤ z and k ≥ k₀ ⟹ D(z, 2^k) ≥ (log 2^k)²/4. Terms of the recurrence with R/2^j < R₀ may be bounded below by 0. Their loss is O(2^{−(k − log₂R₀)}·L²), which the 0.65·L margin absorbs once k is a few steps past log₂R₀. **k₀ ≤ 30 is required** for the 2^99 instance below. k₀ ≤ 32 is enough for 2^128.
3. **Fallback.** If the clean form resists, D ≥ (log 2^k)²/4 − c·log 2^k with explicit c ≤ 1/4 still gives C ≤ 40 at 2^128 (about 38.2 unpadded).

Instances:

| Endpoint | Statement | Status |
|---|---|---|
| `piSG_le_40_of_two_pow128_le` | x ≥ 2^128 ⟹ π_SG(x) ≤ 40·x/(log x)² | required |
| `piSG_le_50_of_two_pow99_le` | x ≥ 2^99 ⟹ π_SG(x) ≤ 50·x/(log x)² | required if k₀ ≤ 30, else report |
| `piSG_le_28_of_two_pow256_le` | x ≥ 2^256 ⟹ π_SG(x) ≤ 28·x/(log x)² | optional |

## Stretch: D ≥ (log R)²/3

The 2-adic recurrence alone cannot give it: at R = 2^27 it gives 105.4, against (log R)²/3 = 116.8. Treat p = 3 exactly as well. The local factor is Σ_k (2/3)^k = 3, against 9/4 from τ. Then use τ(n)/n on the part coprime to 6. If proved, the instances are C ≤ 40 at 2^99 and C ≤ 32 at 2^128. Report honestly if it is not reached.

## Data (script only; extend `scripts/brief34_denominator.*`)

Add a column (S_odd(R) − (log R)²/8)/log R for R = 2^k, k ≤ 27, so the linear coefficient is visible.

## Documentation

Notebook: the updated (C, x₀) table, with the reviewer's estimates beside the proved values; the asymptotic expansion of the odd sum, marked as a heuristic guide and not a theorem; and R₀ and k₀ for each D bound.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-33 stay identical; add brief-34.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statements of `piSG_le_8000_of_two_pow99_le`, `piSG_le_20000_of_two_le`, `piSG_le_forty_of_sgSharperX0_le`, `piSG_le_24_of_two_pow512_le` or `piSG_le_20_of_two_pow1024_le`.
5. No external code without a recorded licence check.

## Out of scope

- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The all-x constant (Brief 34 T3). Leave it for a later brief.
- Asymptotic statements in Lean.
- The papers; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; fingerprints.

## Report

Part A and Part B status; the proved (C, x₀) table; R₀ and k₀; the audit; commit hashes; the tag `brief-35`.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
