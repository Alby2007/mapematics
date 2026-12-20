# Brief 34: independent scoring results

Scored 2026-12-20 against `holdout/brief-34-expectations.md`.
Tag `brief-34` = `f3ff5db4fb5fc4e57e56b97617cf1d21f196ce46` (= master). `brief-33` = `6654056`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-33.
- Lean diff: 6 files, +80267, **0 deletions**. Most of it is `FINGERPRINT_brief34.txt`; the two new source files are `DenominatorBounds.lean` (894 lines) and `ThresholdBounds.lean` (677 lines). Outside Lean there are 28 deleted lines, all in the docs.
- Forbidden-token grep on the added Lean lines: nothing. The only hits are "set_option pp.rawOnError" inside pretty-printer failure messages in the fingerprint file. Brief 33's baseline has the same 120 messages, so this is a printing artefact and not code.
- Rebuilt independently: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8324 jobs). `check.sh` passes.
- The paper at the tag is the reviewer's version (T0).
- I ran `#check` and `#print` myself:
  - `oddTauSum_ge_log_sq_div_eight`: 2^24 ≤ R gives (log R)²/8 ≤ Σ_{odd n ≤ R} τ(n)/n. Here `sgOddUpto N` is the set of odd n in [1, N]. This is the clean form, with no negative term.
  - `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`: 2^k ≤ z and k ≥ 32 give (log 2^k)²/4 − log 2^k ≤ D(z, 2^k). This is the allowed fallback with c = 1.
  - `piSG_le_of_denominator_bound`: the general lemma. The hypotheses are plain: 1 ≤ k, 2^k ≤ z, 0 < a, and a(log 2^k)² ≤ D. The conclusion is π_SG(x) ≤ z + 1 + (1/a)·x/(log 2^k)² + (2^k)²(2 log 2^k + 1)⁵. Nothing is hidden in definitions, so failure mode 2 is avoided.
  - `piSG_le_24_of_two_pow512_le`: x ≥ 2^512 gives π_SG(x) ≤ 24x/log²x.
  - `piSG_le_20_of_two_pow1024_le`: x ≥ 2^1024 gives π_SG(x) ≤ 20x/log²x.
- `#print axioms` gives the standard three for all four endpoints.
- `piSG_le_forty_of_sgSharperX0_le` is unchanged, and so is `piSG_le_8000_of_two_pow99_le` (in UpperBound.lean).

`piSG_le_20_of_two_pow1024_le` supersedes Brief 33's result completely. Its threshold is 2^7168 times smaller and its constant is half. The report's table still lists "2^8192: 40" as if it were a separate entry; it is now redundant.

## T0 notebook fixes

- **Selberg constant.** The derivation of D ~ (log R)²/(2C_SG) and the limit 8C_SG is in the notebook. The Cai–Lu quotation is page-level: page 275 gives π₂(x) ≤ bCx/log²x with C = 2∏(1 − 1/(p − 1)²), attributes b = 8 + o(1) to Selberg (1949) and b = 4 to Bombieri–Davenport (1966). This confirms 8C_SG in the same normalisation, so Brief 33's figure was right and my first flag was wrong. The notebook says clearly which part is quotation and which is explanation. Good.
- **Size-averaged prediction.** `data/brief33_size_averaged.csv` gives 0.6127, 0.5365, 0.3174 and 0.1175 at θ = 1/3, 0.35, 0.40 and 0.45 with uniform averaging. These match my 0.613, 0.537, 0.318 and 0.118. The 1/log-weighted version gives 0.6075, 0.5312, 0.3123 and 0.1141, within 1% of observed. The sentence about where the gap is largest is corrected.
- Minor: notebook line ~925 still calls 40 "the explicit uniform constant". Next time it should point to the (C, x₀) table.

## Was C ≤ 40 at 2^128 reachable?

Not with what was proved. I optimised the dyadic exponent using exactly the proved lemmas: D ≥ (log R)²/4 − log R for k ≥ 32, the error R²(2 log R + 1)⁵ and the height z + 1. These give the following, before any padding:

| x ≥ | best C (proved lemmas) | η |
|---|---|---|
| 2^99 | 73.0 | 0.323 |
| 2^128 | 42.4 | 0.336 |
| 2^160 | 35.6 | 0.356 |
| 2^192 | 31.6 | 0.375 |
| 2^256 | 27.1 | 0.398 |
| 2^512 | 21.3 | 0.439 |
| 2^1024 | 18.7 | 0.466 |

So the 2^128 miss is genuine: the −log R term in the fallback costs about 15% there. Devin's explanation (a "seventh-power error estimate too weak") is only part of it. The 2^99 and 2^128 targets needed the clean (log R)²/4 or the /3 stretch. My 70% prediction for 2^128 assumed the clean /4. I should have priced the fallback.

Devin also left cheap wins on the table. The general lemma already supports C ≤ 80 at 2^99, which beats the old 8000 at the same threshold by a factor of 100. It also supports C ≤ 40 at 2^160 and C ≤ 30 at 2^256. These are new instances only, with no new mathematics. Reporting 8000 at 2^99 followed the brief's wording ("report the best C actually proved"), but that wording was meant to cover instances Devin could try.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 notebook fixes | done | Done; page-level Cai–Lu quotation |
| T1.1 odd τ ≥ L²/8 clean | ~70% clean, R₀ ≤ 2^20 | Clean, R₀ = 2^24 (slightly above the prediction) |
| T1.2 D ≥ L²/4 | ~75% clean or c ≤ 1 | Fallback, c = 1, k ≥ 32 |
| T1.3 D ≥ L²/3 | ~40% | Not attempted |
| T2 C ≤ 40 from 2^128 | ~70% | Missed, and correctly not forced. Impossible with the fallback |
| T2 C ≤ 40 from 2^99 | ~30% | Missed |
| T2 C ≤ 24 from 2^512 | ~65% | Done |
| T2 C ≤ 20 from 2^1024 | ~60% | Done |
| T3 all-x ≤ 200 | ~35% | Not proved |
| T4 data | done | Done. At R = 2^27, D = 175.7 against (log R)²/(2C_SG) = 132.6, and the proved bound is 68.8 |
| T5 docs | done | Done |

## Failure modes

1. Changed statements of the old theorems: no.
2. Hidden constants or a non-explicit x₀: no.
3. Asymptotic claimed as proved: no. The notebook marks 8C_SG as an asymptotic limit, not a theorem.
4. Forced table: no. The misses are reported as misses.
5. Loose 8C_SG wording: fixed, with a page-level quotation.
6. "New" wording, paper edits, old edits: none.

## Verdict

A solid partial result. The threshold for a constant of about 20 came down from 2^8192 to 2^1024, and the general packaging lemma makes further instances cheap. The low thresholds need the clean (log R)²/4 bound (removing the −log R) or the /3 refinement. The quickest next win is a few extra instances from the existing lemma: 80 at 2^99, 40 at 2^160 and 30 at 2^256.
