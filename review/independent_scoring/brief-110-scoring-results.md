# Brief 110: independent scoring results

Scored 2026-12-27 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `978dd8e`.

## Verdict

**Full marks. Job 1 is complete.** `chenCount311_lower_of` is machine-checked. From `wellFactorableLevel_obligation (29/50)` alone, for all large X at least K·X/(log X)² primes p ∈ (X, 2X] have Ω(2p + 1) ≤ 2 and every prime factor of 2p + 1 ≥ X^{3/11}, with K Theorem 41's constant.
- **H is the only premise,** in the statement and in the baseline, and it stays open.
- **Every record** (README, STATUS, notes §65) says the count is conditional, that H is not known for the class of 2p + 1, and that the unconditional exponent is 13/96.
- **The grid and margin** clear the full budget with room: D₁ = 0.08483 against the required 0.09083, and doubled-units slack 0.0065.

## Checks

| Check | Result |
|---|---|
| History linear from `ae75e33`, no merges, 7 commits | yes |
| T0 (`30c1348`): spec and Brief 109 scoring, byte-identical | yes (2 files) |
| Paper changed | no |
| Lean files | additions only (grid, margin, count, sanity, audit) plus the registries |
| Obligation baseline | additions only (0 removed); `HYP wellFactorableLevel_obligation … status=open` |
| `lake build` | OK, 18829 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken references; records at brief 110, 0 disagreements; **42 endpoints**; fidelity up to date (139 mapped) |
| **`#print axioms`** (mine): `chenCount311_lower_of`, `chenCount311_lower_of_omega`, `chenMargin311_ge` | all `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | message describes the freeze |

## Independent recomputation (mine)

- **The grid,** from the definitions in exact fractions:
  - a_i = max(3/11, (109 + i)/400);
  - b_{i,k} = min(max(a_i, (109 + i + k)/400), (201/200 − a_i)/2);
  - K_i = (76 − 3i)/2, over 25 columns;
  - **D₁ = 0.0848328880**, under the proved 8484/100000.
- **The margin,** in doubled units: 2·log(1.123)/2.123 − 2·(18/11)·(1/2.994)·0.08484 = 0.016545, against the budget 0.01. The slack is 0.006545, matching the builder.
- **The exponent** in the counted set is real: `(X : ℝ) ^ ((3 : ℝ) / 11)` in the source (`#check` drops the ascription).
- **Sanity:** chenCount311 10 = 3. For p ∈ {11, 13, 17, 19}, 2p + 1 ∈ {23, 27, 35, 39}; 27 = 3³ is out, and 10^{3/11} ≈ 1.87, so every prime factor qualifies.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Grid with coverings | ~85% | yes (25 columns, 494 cells, threshold 201/200, largest box 0.67125 ≤ 7/10) |
| D₁ in [0.080, 0.090] | ~75% | 0.0848 |
| Mass bound, `_proved` | ~90% | yes |
| Margin at c = 1/100 | ~85% | yes |
| Decision point used | ~10% | no |
| Count with Theorem 41's K | ~80% | yes |
| Chain to `chenCount1396` | ~95% | yes |
| Records say "conditional" | ~90% | yes, everywhere checked |
| Stall | ~10% | no |
| Lines 700–1,800 | | 569 (under) |

My estimate of D₁ (0.0875) was a little high; the grid did better.

## Job 1 in total (Briefs 104–110, less the 106 survey)

| Brief | Lines | What |
|---|---|---|
| 104 | defs only | H stated; θ\* = 289/500 |
| 105 | 1,671 | boxed weights, Lemma 1, bilinear splitting |
| 107 | 1,429 | main terms; Iwaniec's Theorem 1 |
| 108 | 877 | {2p + 1} instance under H; `chenMainGenWF_lower` |
| 109 | 734 | mechanical generalisations; `chenCount311_lower_of_margin` |
| 110 | 569 | grid, margin, `chenCount311_lower_of` |

## Paper v58 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 58.docx`, and pp. 24–25 render-checked; 0 nested sub/sup; 0 em dashes.
- **A new Hypothesis (WF<sub>θ</sub>),** stated in the paper's style, matching `wellFactorableLevel_obligation`:
  - the bilinear sums of remainders for 2p + 1, with coefficients bounded by 1 on squarefree m < ⌈x^μ⌉ and n < ⌈x^{θ−ε−μ}⌉ with odd prime factors below z ≤ x^{(θ−ε)/2};
  - a bound C(ε, A)·X/(log x)^A.
- **Theorem 42 (conditional):** assuming (WF<sub>29/50</sub>), the count with every prime factor ≥ X<sup>3/11</sup> and K as in Theorem 41. Its proof sketch covers Iwaniec's sieve [19], the H-conditional S₁ bound at x<sup>579/1000</sup>, the diagonal y = z, the switched sums at level ½ (Theorems 39 and 41), and the 494-cell grid.
- **A remark:**
  - (WF<sub>θ</sub>) is open;
  - fixed-class levels up to x<sup>4/7</sup> are known [20];
  - the class −1/2 mod d varies, and no proof above x<sup>1/2</sup> is known to us;
  - the spectral input is unavailable in Lean;
  - a conditional derivation of [17]'s exponent along our route, saying nothing about [3]'s method;
  - the unconditional exponent remains 13/96, and the minimal level is about x<sup>289/500</sup>.
- **The abstract:** its stale last clause ("remaining inputs … isolated as explicitly named hypotheses") is replaced by the unconditional X<sup>13/96</sup> count and the conditional X<sup>3/11</sup> one.
- **The introduction:** one sentence on Theorem 42.
- **§10:** the tag becomes brief-110; a new line lists `chenCount311_lower_of`, `_omega`, `iwaniecSieve_lower` and `chenMainGenWF_lower`.
- **References:** [19] Iwaniec, Acta Arith. 37 (1980), 307–320; [20] Bombieri–Friedlander–Iwaniec, Acta Math. 156 (1986), 203–251.

**For the next brief's T0:** v58 adds a numbered Theorem 42 and a hypothesis. The fidelity tooling will need a row for Theorem 42 (`chenCount311_lower_of` and `_omega` as *statement*, with `wellFactorableLevel_obligation` as the matching hypothesis) before the check passes. The definitions audit should also check Hypothesis (WF<sub>θ</sub>)'s wording against `WellFactorableHyp.lean`.
