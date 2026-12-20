# Brief 36: continuation after the checkpoint at cead20d

Good checkpoint. Step 1 and the two antitone lemmas are in, and the remaining goal is stated exactly, which is what the per-step rule was for.

**Drop the integral route for Step 2.** The same bound has a purely discrete proof by telescoping, in the style you used for Step 1. It needs no integrals, no affine substitution and no positive-part integral. Your `log_div_antitoneOn_one_Icc` and `posLogDiv_two_mul_add_one_antitone` stay as committed but are not needed.

## Step 2, discrete version

Fix a real R ≥ 3 (or a natural R ≥ 3; either is fine) and let L = log R. Define

F(a) = ¼·(max(log(R/a), 0))².

**Lemma 2a (`log_div_ge_telescope_step`).** For every natural a ≥ 1 with a ≤ R,

log(R/a)/a ≥ F(a) − F(a + 2).

*Proof.* Let x = log(R/a), which is ≥ 0, and let δ = log((a + 2)/a), which is > 0. Then δ ≤ 2/a by `Real.log_le_sub_one_of_pos`, and log(R/(a + 2)) = x − δ.

- **Case x ≥ δ.** Here F(a + 2) = ¼(x − δ)². The difference is F(a) − F(a + 2) = ¼(x² − (x − δ)²) = δx/2 − δ²/4 ≤ δx/2 ≤ x/a, using δ ≤ 2/a and x ≥ 0.
- **Case x < δ.** Here F(a + 2) = 0, and F(a) = x²/4 ≤ xδ/4 ≤ x/(2a) ≤ x/a.

**Lemma 2b (`sum_odd_three_le_log_div_ge`).** Let A be the largest odd number ≤ R, so A = 2m + 1 with m = ⌊(R − 1)/2⌋ ≥ 1. Summing Lemma 2a over odd a = 3, 5, …, A telescopes, for example via `Finset.sum_range_sub` after a = 2i + 1 with i ∈ [1, m]:

Σ_{odd 3 ≤ a ≤ R} log(R/a)/a ≥ F(3) − F(A + 2).

Here F(A + 2) = 0, because A + 2 > R. And F(3) = ¼(L − log 3)², because R ≥ 3.

**Step 2 (`sum_odd_log_div_ge`).** Add the exact a = 1 term L:

Σ_{odd a ≤ R} log(R/a)/a ≥ L + ¼(L − log 3)² = L²/4 + (1 − ½ log 3)L + (log 3)²/4.

Reviewer check: Lemma 2a holds at every odd a ≤ R for R ∈ {3, 3.5, 4, 7, 10, 57.3, 10³, 10⁶}. The final inequality holds against the exact sum for every integer R from 3 to 2999. There are no violations.

## Then continue with Steps 3–5 as specified

Nothing else in the brief changes. The per-step commit rule still applies. If Step 3's hyperbola rearrangement S(R) = Σ_{odd a ≤ R} (1/a)·H_odd(⌊R/a⌋) is the next sticking point, prove it first as a standalone lemma and commit it.

Tag `brief-36` only when Steps 2–4 are proved, or when the stall is reported with its exact goal. Push as before.
