# Math Atlas: Brief 34

**Bringing the threshold down: π_SG(x) ≤ C·x/(log x)² from small x₀**

## Framing

Brief 33 proved π_SG(x) ≤ 40·x/(log x)² for x ≥ 2^8192. The constant is fine, but the threshold is astronomical. Almost all of it is avoidable: it comes from slack, not from mathematics. This brief brings the threshold down and, along the way, the constant.

The reviewer's diagnosis follows. Use it as a guide, not as a proof.

1. **Bookkeeping.** The chain behind `two_pow125_mul_log_pow175_le_x` bounds the error R²(2 log R + 1)⁵ by a power of log x near 175. The true requirement is about x^{1−2η} ≥ (log x)⁷ with R ≈ x^η. Done carefully, the existing D-bound already gives C ≤ 40 from about 2^1024.
2. **The lower-order terms of the hyperbola bound.** `truncatedSelbergDenominator_ge_hyperbola_log_sq` gives (log R)²/8 − 4 log R − 7, and at moderate R the −4 log R term swamps everything. The reviewer's data show that Σ_{odd n ≤ R} τ(n)/n ≥ (log R)²/8 for every R ≤ 2·10⁷. No negative term is needed.
3. **The even part.** Lemma 5's rad-expansion gives D(z, R) ≥ Σ_{n ≤ R} h(n) with h(p^k) = ν(p)^k, but only the odd n are used. Since h(2^k m) = 2^{−k} h(m), the even n give back almost a factor 2:
   Σ_{n ≤ R} h(n) ≥ Σ_{k ≥ 0} 2^{−k} Σ_{odd m ≤ R/2^k} τ(m)/m,
   which is about (log R)²/4. Data: Σ_{n ≤ R} h(n) ≥ (log R)²/4, and even ≥ (log R)²/3, for every R ≤ 2·10⁷.
4. **Local factors at 3.** Splitting off p = 3 exactly gives the factor Σ_k (2/3)^k = 3 in place of Σ_k (k + 1)/3^k = 9/4. The asymptotic bound becomes (log R)²/3.

For orientation: D(z, R) ~ (log R)²/(2C_SG) with C_SG ≈ 1.3203, so this method cannot beat 8C_SG ≈ 10.56 at R = x^{1/2}. With D ≥ (log R)²/4 and the best R, the reviewer's estimate of the best constant at each threshold is:

| x ≥ | D ≥ (log R)²/8 | D ≥ (log R)²/4 | D ≥ (log R)²/3 |
|---|---|---|---|
| 2^99 | 87 | 45 | 34 |
| 2^128 | 72 | 37 | 28 |
| 2^256 | 51 | 26 | 19 |
| 2^512 | 42 | 21 | 16 |
| 2^1024 | 38 | 19 | 14 |

These estimates ignore all padding. Report what is actually proved.

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-33-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
- `specs/math-atlas-brief-34.md`.

Freeze `FINGERPRINT_brief33.txt`.

Notebook fixes (`docs/sophie_germain_notebook.md`):

1. **Selberg constant.** State that 8C_SG is the asymptotic limit of the pure two-dimensional Λ² sieve at level x^{1/2}. Include the short derivation: D ~ ½·∏_p (1 + g(p))(1 − 1/p)²·(log R)² = (log R)²/(2C_SG). Also state that Bombieri–Vinogradov-type input halves it, which is the Bombieri–Davenport factor 4 relative to Hardy–Littlewood in the twin-prime case. Quote one source, with the page and the exact displayed inequality, for the twin-prime version of each statement. If you cannot find a page that says it, say so and keep the derivation only.
2. **Finite-x prediction.** The Brief 33 prediction treats every 2n + 1 as size X. Replace it, or supplement it, with the size-averaged version: for N = 2n + 1 < X, use the effective exponent t = θ log X/log N in log((1 − t)/t), and weight by the density of prime n. The reviewer gets 0.613, 0.537, 0.318 and 0.118 at θ = 1/3, 0.35, 0.40 and 0.45, against observed 0.601, 0.525, 0.310 and 0.113. Recompute it, report your numbers, and correct the sentence about where the gap is largest.

## T1. Better lower bounds for D (formal, main work; `SophieGermain/DenominatorBounds.lean`)

All for 256 ≤ R ≤ z, or for whatever explicit R₀ you can reach. Smaller R₀ is better.

1. **`oddTauSum_ge_log_sq_div_eight`**: Σ_{odd n ≤ R} τ(n)/n ≥ (log R)²/8, with no negative term. If that fails for small R, prove it for R ≥ R₀ and record R₀.
2. **`truncatedSelbergDenominator_ge_log_sq_div_four`**: D(z, R) ≥ (log R)²/4. Use the 2-adic decomposition of Σ h. If the clean form is out of reach, prove (log R)²/4 − c·log R with explicit c ≤ 1, and say so.
3. **Stretch, `truncatedSelbergDenominator_ge_log_sq_div_three`**: D(z, R) ≥ (log R)²/3. Treat p = 2 and p = 3 exactly, and use τ(n)/n on the part coprime to 6. The same fallback with an explicit linear term is allowed.

Do not prove the asymptotic (log R)²/(2C_SG). It needs Euler product tails and gains little here.

## T2. Packaging with a free exponent (formal; `SophieGermain/ThresholdBounds.lean`)

1. **`piSG_le_of_denominator_bound`**: one general lemma. Its inputs are R = 2^k ≤ z, a lower bound D(z, R) ≥ a·(log R)², and the sharpened error R²(2 log R + 1)⁵ from Brief 33. Its conclusion is an explicit bound for π_SG(x). State the hypotheses as plain inequalities between x, k and a. Hide no constants in definitions.
2. **Instances**, each with an explicit x₀ given as a power of 2:

| Target | Required | Stretch |
|---|---|---|
| C ≤ 40 | x ≥ 2^128 | x ≥ 2^99 |
| C ≤ 24 | x ≥ 2^512 | x ≥ 2^256 |
| C ≤ 20 | x ≥ 2^1024 | C ≤ 16 at x ≥ 2^1024 |

Pick the exponent η = k/log₂ x per instance (a dyadic formula like Brief 33's `sgFortyEightDyadic` is fine). If a target misses, report the best C actually proved at that threshold. An honest table beats a forced one.

The 2^99 stretch matters. It would replace Brief 30's `piSG_le_8000_of_two_pow99_le` at the same threshold with a constant 200 times smaller.

## T3. Stretch: a smaller constant for all x ≥ 2 (formal; same file)

Brief 30's all-x constant 20000 is dominated by small x. Combine three things:

- the trivial bound π_SG(x) ≤ π(x) ≤ c·x/log x, using whatever explicit Chebyshev-type bound mathlib provides (record which one, and c);
- the T2 bounds from a moderate threshold;
- the T1 bounds with a small R₀ in between.

Target: **π_SG(x) ≤ 200·x/(log x)² for all x ≥ 2** (`piSG_le_200_of_two_le`). Report the constant actually proved if 200 is out of reach. Keep the old 20000 theorem; add the new one alongside it.

## T4. Data (script only, no Lean; `scripts/brief34_denominator.*`)

For R = 2^k with k ≤ 27 (or as far as is cheap), tabulate:

- the exact D(R) (squarefree sum of g);
- Σ_{n≤R} h(n) and Σ_{odd n≤R} τ(n)/n;
- the three proved lower bounds;
- (log R)²/(2C_SG).

This shows how much slack is left in each.

## T5. Documentation

- Notebook: the diagnosis, the D bounds, and the threshold table (proved C against x₀, beside the reviewer's estimates above).
- `docs/mathlib_readiness.md`: add the divisor-sum lower bounds of T1 if they are generic.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-32 stay identical; add brief-33.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statements of `piSG_le_forty_of_sgSharperX0_le`, `piSG_le_20000_of_two_le` or `piSG_le_8000_of_two_pow99_le`.
5. No external code without a recorded licence check.

## Out of scope

- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The asymptotic constant (log R)²/(2C_SG) in Lean.
- The papers; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; `#print` of any new definitions; fingerprints.

## Report

T0 to T5 status, a table of proved (C, x₀) pairs, the D bounds with their R₀, the T4 headlines, the audit, commit hashes, and the tag `brief-34`.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
