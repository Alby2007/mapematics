# Brief 35: continuation after the checkpoint at 42863e8

Good checkpoint; keep going from it. (Revised: step 2(b) now uses truncated intervals and needs R ≥ 3, and 2(c) treats R < 3 separately.) The reviewer has checked both blockers numerically. Here are routes that avoid them.

## 1. `piSG_le_80_of_two_pow99_le`: use fixed k on intervals, not a floor formula

At x ≈ 2^99 with k = 32, the error term R²(2 log R + 1)⁵ is about 26·x/(log x)² of the 80. That is fine, but no single k works across [2^99, 2^160). With k fixed, the main term grows like (log x)² and the error and height shrink like (log x)²/x.

**Interval lemma.** Fix k ≥ 32 and integers 99 ≤ a < b. For 2^a ≤ x < 2^b, Brief 34's general lemma gives

π_SG(x)·(log x)²/x ≤ (b log 2)²/D_k + E_k(a) + H_k(a),

where:
- D_k = (k log 2)²/4 − k log 2;
- E_k(a) and H_k(a) are the error and height normalised at x = 2^a.

This holds because (log x)²/x decreases for x > e², and the main term increases with x. Bounds at the two endpoints, with no floors in k.

**A cover, using only Brief 34's D bound (k ≥ 32), with C ≤ 78:**

| k | x-range | reviewer's bound |
|---|---|---|
| 32 | [2^99, 2^104) | ≤ 78 |
| 33 | [2^104, 2^128) | ≤ 78 |
| 40 | [2^128, 2^160) | ≤ 78 |
| (existing) | x ≥ 2^160 | `piSG_le_40_of_two_pow160_le` |

Combine the four pieces into `piSG_le_80_of_two_pow99_le`.

## 2. Part B: an elementary bound with a linear term, valid for all R ≥ 1

L/2 is not needed. Any linear coefficient above (log 2)/4 ≈ 0.17, plus constants, gives the clean /4. The following gives about 0.45, with no R₀:

**(a) Odd harmonic.** For odd b ≥ 3 we have 1/b ≥ ½∫_b^{b+2} dt/t. Keep the b = 1 term exactly. Then for every real y ≥ 1,

H_odd(y) = Σ_{odd b ≤ y} 1/b ≥ ½ log y + c, with c = 1 − ½ log 3 ≈ 0.4507.

For y ∈ [1, 3), H_odd = 1 ≥ ½ log 3 + c holds with equality at the top.

**(b) Weighted odd sum (R ≥ 3).** The function f(t) = log(R/t)/t is nonnegative and decreasing on [1, R]. Keep a = 1 exactly. For odd a ≥ 3, use the **truncated** interval:

f(a) ≥ ½∫_a^{min(a+2, R)} f(t) dt.

Do not use the full interval [a, a + 2]. For the last odd a it can run past R, where f is negative. The truncated intervals cover [3, R], so

Σ_{odd a ≤ R} f(a) ≥ L + ½∫_3^R f(t) dt = L²/4 + (1 − ½ log 3)L + (log 3)²/4, where L = log R.

This needs R ≥ 3. For 1 ≤ R < 3 the sum is just L, which is smaller than the right-hand side.

**(c) Hyperbola.** S(R) = Σ_{odd n ≤ R} τ(n)/n = Σ_{odd a ≤ R} (1/a)·H_odd(R/a). For R ≥ 3, apply (a) inside and then (b) and (a) again. For 1 ≤ R < 3, S(R) = 1, and the right-hand side is at most 0.996 there, so check that range directly:

**S(R) ≥ L²/8 + 0.45·L + 0.35 for all R ≥ 1.**

The reviewer checked this against the exact S(R) for every R < 3000 and at R = 2^27 (52.6 ≤ 56.2). No failures.

**(d) Even part.** Feed (c) into Brief 34's recurrence Σh(2^k) ≥ Σ_{j=0}^{k} 2^{−j} S(2^{k−j}). Since (c) holds down to R = 1, there is no tail to discard. The reviewer evaluated the finite sum Σ_{j=0}^{k} 2^{−j}[((k−j)ℓ)²/8 + 0.45(k−j)ℓ + 0.35], with ℓ = log 2, against (kℓ)²/4 for every k from 0 to 199. It is never smaller, and the margin is 4.3 at k = 10, 11.9 at k = 30 and 16.9 at k = 43.

So **`truncatedSelbergDenominator_ge_log_sq_div_four` should hold for every k ≥ 0** (with 2^k ≤ z), and in particular with k₀ ≤ 30.

Name (c) `oddTauSum_ge_log_sq_div_eight_add_linear`, with the constants you actually prove. The brief's `…_add_half_log` target is replaced by this.

## 3. Part B instances

With the clean /4:

| Target | Suggested cover (fixed-k intervals) |
|---|---|
| 40 at 2^128 | k = ⌊n/3⌋ with n = ⌊log₂ x⌋ gives worst 37.9 on [2^128, 2^160); or about six fixed-k pieces (k = 43, 44, 45, 47, 49, 52), each ≤ 38.5. Above 2^160, use the existing 40 instance. |
| 50 at 2^99 | five fixed-k pieces (k = 30, 31, 33, 36, 37 on [99, 102), [102, 106), [106, 113), [113, 123), [123, 128)), each ≤ 48. Above 2^128, use the 40 instance. |

All values are the reviewer's, unpadded. Report what you prove.

## Unchanged

Constraints, rules, audit and report as in the brief. Tag `brief-35` only when Part A is complete and Part B is either done or honestly reported. Push as before.
