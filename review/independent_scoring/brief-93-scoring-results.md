# Brief 93: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `ce0dce5`.

## Verdict

**Full marks, with one process note.** The quantitative Chen endpoint is machine-checked with no premises: for all X ≥ X₀,

vConst·2e^γ/1600 · X/(log X)² ≤ #{p ∈ (X, 2X] prime : Ω(2p + 1) ≤ 2, every prime factor of 2p + 1 ≥ X^{1/10}}.

- The constant is an explicit closed form, about 3.6·10⁻⁸. X₀ is ineffective.
- The plain and cumulative forms and the consistency corollary are built.
- The records honestly say "explicit K, ineffective X₀" and "X^{1/10}, not t^{3/11}".

**Process note:** the freeze landed in a commit titled for a docstring fix. That was disclosed, not amended (correctly, since master was pushed), and the content is the gated tree. Recorded, with no deduction.

## Checks

| Check | Result |
|---|---|
| History linear from `84083fd`, no rewrites | yes |
| T0 (`55e568c`): spec, Brief 92 scoring, paper v49; byte-identical; nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Frozen files | untouched; `ChenDyadic.lean` unchanged. New files only: `ChenCount.lean`, `SanityChen.lean`, the audit. |
| `lake build` | OK, 18719 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links in 66 files; records check at brief 93; endpoint map 36, up to date; fidelity catalogue up to date |
| Baseline | 13 HEADLINE and 13 closure lines added; no existing line changed |
| **`#print axioms PsiQ2.ChenCount.chenCount_lower`** (mine, scratch file) | `[propext, Classical.choice, Quot.sound]` |
| **My own sanity check** (scratch file) | the counted set at X = 20 is exactly {23, 29}, so chenCount 20 = 2. This matches my hand computation (2p + 1 = 47, 59, 63 = 3²·7, 75 = 3·5²). `decide` alone does not reduce the noncomputable count; I used the builder's simp/`interval_cases` method. |

## The statements, read in the source

- **`chenCount X`** is the card of `(Ioc X (2X)).filter (p.Prime ∧ IsAlmostPrime 2 (2p + 1))`. That is (X, 2X] exactly, with multiplicity.
- **`chenCountRough X`** adds ∀ r prime, r ∣ 2p + 1 → X^{1/10} ≤ r. `chenCountRough_le_chenCount` is proved.
- **`chenCount_lower`:** ∃ X₀, ∀ X ≥ X₀, `vConst * (2 * exp γ) / 1600 * X / log X ^ 2 ≤ chenCountRough X`. **K is a literal closed form, not an existential.**
- **`chenCount_lower_plain`** gives the same bound for `chenCount`. **`chenCountUpTo_lower`** gives the bound /6400 for p ≤ X, with `Iic X` (so p = 0 and 1 are included, harmlessly, since they are not prime).
- **`dyadicWeighted_sub_exc_le`** is the counting lemma, with the hypotheses x ≥ 2 and N < z·y³.
- **`exists_prime_almostPrime_two_mul_add_one_of_chenCount`** re-derives the Brief 90 endpoint.
- **The η budget** is as documented: E/100 − E/400 − 3E/1200 = E/200, then × X₁V₁, giving vConst·E/400. Using `exc_small` at K₁/2 gives K = K₁/4.
- **The numbers** match mine: vConst ≈ 1.633·10⁻⁵, K₁ ≈ 1.454·10⁻⁷, K ≈ 3.635·10⁻⁸.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 | ~85% | done, K₁ as predicted |
| WS2 | ~85% | done |
| K explicit | ~75% | done |
| Cumulative | ~85% | done |
| Sanity | ~80% | done (both, without the witness fallback) |
| Finding | ~5% | none |
| Lines | 250–700 | 466 |

## Paper v50 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 50.docx`, and p. 22 was render-checked.
- **The Theorem 41 statement:** with no hypothesis, there is X₀ such that for every integer X ≥ X₀, at least K·X/(log X)² primes p ∈ (X, 2X] have 2p + 1 with at most two prime factors (with multiplicity), each ≥ X^{1/10}. Here K = 2e^γc₀/1600, with c₀ = exp(−(6/log 2 + 2 − log log 2)), and X₀ is not effective. Then: "In particular there are infinitely many…".
- **The proof sketch** gains a sentence on the count: weighted sum ≥ 2e^γc₀X/(400(log X)²), weights ≤ 2, exceptions of smaller order.
- **The closing paragraph:** "states only that there are infinitely many…" becomes the count, with K ≈ 3.6·10⁻⁸ and an ineffective X₀, and with X^{1/10}, weaker than [17]'s t^{3/11}. "Its constants are ineffective" becomes "Its threshold is ineffective".
- **The abstract and introduction** state the quantitative form, with an ineffective threshold.
- **§10** gains `chenCount_lower`, `chenCount_lower_plain` and `chenCountUpTo_lower`.
- **Checks:** 0 nested sub/sup and 0 em dashes.

**For the next brief:** the Theorem 41 statement changed, so after T0 commits v50, `FIDELITY_STATEMENTS.md` will be stale and the fidelity check will fail until it is regenerated. The fidelity map row for Theorem 41 should then list the count declarations with the role *statement*, not *consequence*.
