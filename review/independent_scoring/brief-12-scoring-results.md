# Brief 12 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-17 against `holdout/brief-12-expectations.md`, written before any Brief 12 output existed. Repo state reviewed: `a29fcaf` (tag `brief-12`); freeze order correct (Tier 2 07:33, census 07:37, agent 09:13).

## Headline

Good engineering, a misread result.

- **Engineering.** Tier 2 is now a real program. The `maxErrors` truncation trap (after 100 errors Lean stops elaborating, so every later block looks like a clean "hit") is a genuine, useful catch, and both invalid runs were archived unanalysed. That is exactly the right handling.
- **The headline result is misread.** The "reverse-direction association" (guided 6/48 vs unguided 1/63, two-sided p = 0.041, CMH p = 0.013) is in fact **guided higher**, the direction the brief was testing. The pre-registered one-sided test pointed the wrong way, with a false justification. More importantly, **the whole guided excess is contamination**: all four guided Tier 2 hits are the calibration items Tier 2 was tuned on for 14 iterations, and the other two guided resolutions are Wedderburn closures mislabelled `already_general`. Remove those and it is **guided 0/42 vs unguided 1/63**. There is still no evidence that the map helps.
- **The census isn't a census.** 116 candidates descended from the Brief 10/11 lineage (IDs `v2-…`), of which Tier 2 can even express 35.

## Part A

Done as specified (rescoring, operator completeness, cosmetic detector, ledger v2). Not re-checked line by line; the downstream outputs are consistent with them.

## Tier 2 and calibration

- **3 of 7, below the 5 of 7 bar.** The brief said to improve Tier 2 and re-run, and calibration was not frozen. Instead Tier 2 was frozen below the bar, with a documented deviation. The structural reasons given are mostly fair: no `Fintype (Subgroup G)`, `ncard`/`encard` noncomputable, no automation for noncommutative polynomial arithmetic. But the S3 normality case was solved in Brief 9 by exhibiting a conjugating element, which a probe-plus-lemma tactic entry could do. So "structural" really means "outside what decide/norm_num can do", not impossible.
- **Scope: 35 of 116 candidates** (single type variable only). Disclosed. It means Tier 2 is a narrow instrument, and the census mostly measures what it can't reach.
- **Convention dependence:** the `orderOf_dvd_natCard` hits use probe x = 0, so orderOf 0 = 0 and "0 ∤ n". That is the convention-dependent form flagged in Brief 10. The degeneracy guard should have tagged it.

## The census

| reported | finding |
|---|---|
| "every gated candidate", no cap or ranking | the pre-freeze pool is 244 candidates with Brief 10 IDs, gated to 116: the Brief 10/11 lineage, not a regeneration from the inventory. The brief expected hundreds to a couple of thousand |
| 3 already_general | all 3 are `tc-field-to-divisionring` Tier 1 hits on finite-field lemmas (`isSplittingField_of_card_eq`, `orderOf_frobeniusAlgEquivOfAlgebraic`, `degree_pos_of_irreducible`). The first two are Wedderburn cases and should be `equivalent_by_wedderburn` (Brief 10 label). Only `degree_pos_of_irreducible` is plausibly a true already_general |
| 4 refuted_tier2 | `isDomain_iff_prime` (trivial quotient), `isOfFinOrder_of_finite`, `orderOf_dvd_natCard` × 2: **all four are calibration items or their siblings**, refuted in Briefs 9 to 11 |
| per-witness table | ZMod 2 does most of the work, as predicted, but on items already known |

**So the census found no refutation, and no already-general result, that wasn't known before this brief.** That is consistent with the findings' own conclusion that "within automation's reach, mathlib's weakenings are either already there or broken on tiny structures". But the reach is 35 statements, most of them already studied.

## The map comparison

- **The pre-registration error.** The frozen plan's primary test is one-sided with "alternative = guided LOWER", justified by "the Brief 11 pre-registration tested guided < blind". That's wrong: Briefs 9 to 11 tested whether the map *helps*, i.e. guided higher. Under the intended direction, 6/48 vs 1/63 gives one-sided p ≈ 0.025. So the result was reported as "null in the pre-registered direction, with a reverse association", when it is really "the hypothesised direction, nominally significant".
- **Why it doesn't count.** Calibration items are past map-guided refutations, and Tier 2 was iterated 14 times until it hit them. Those same items sit in the census, labelled guided. That builds a guided advantage into the measurement. Excluding the calibration-contaminated and Wedderburn items: guided 0/42, unguided 1/63.
- **Verdict.** No evidence of a map effect, now across Briefs 9, 10, 11 and 12. The findings' "plausible selection mechanism" caveat points at the right kind of explanation, but not the specific one: tuning on the test set.

## Agent tier

- Position 0: `Polynomial.dvd_C_mul`, Field to CommRing + IsDomain, refuted over ℤ (C 2 ∣ C 2·X but C 2 ∤ X). **Valid and faithful.** It is the obvious break (2 isn't a unit in ℤ), but it's real and compiles.
- Position 1: unresolved; the window ran 419 seconds, under the floor.
- **Timing records aren't harness-enforced.** Pos 0 logs `window_s: 900` but its timestamps span about 17.7 minutes. Pos 1's correction note says the end record's window was "a manual reconstruction artifact — Window objects do not persist across harness shell invocations". The harness doesn't actually hold a window open; the agent reconstructs it.
- 2 of 30 positions done.

## Holdout predictions

| prediction | result |
|---|---|
| S3 and multiplicative ZMod monoids carry most refutations | ZMod 2 did; S3 never fired (calibration miss) |
| Operator explains variance more than guidance | can't test cleanly: the guided excess is calibration contamination, not operator |
| Polynomial families unresolved by Tier 2 | **yes**, all of them |
| Blind items (`pow_card_eq_one`, Cauchy finite-drop, Lagrange, isUnit_iff_degree_eq_zero, degree-1 irreducible) | none in the pool (n/a) |
| Unstratified test shows a spurious effect, stratified doesn't | half right: a spurious effect appeared, but stratification didn't remove it, because the cause was contamination, not operator mix |
| Red flags: calibration through per-item helpers | partly: the instance prelude and per-family tactics (`rw [orderOf_zero]; norm_num`) were found by iterating on the calibration items themselves |
| Red flags: agent windows under 8 minutes | pos 1 |

## Scores at a glance

| part | score |
|---|---|
| Tier 2 engineering | real, with a valuable maxErrors finding; narrow scope (35/116) |
| Calibration | 3 of 7, below the bar; frozen anyway (disclosed) |
| Census | 116 candidates, not a full pool; no new outcomes |
| Map comparison | misdirected pre-registration; guided excess is contamination; no evidence of a map effect |
| Agent tier | 1 valid refutation (obvious), 2 of 30 done; timing reconstructed by the agent |
| Part E | empty (correct) |

## Where this leaves the generalisation line

Four briefs in, the output is one small genuine upstream gap (PR #47477) and a repeated null on whether the map helps. The automated route is capped by Lean's decidability: `orderOf`, `ncard` and subgroup lattices are all noncomputable. The agent route has never been run at real effort. I'd stop investing in this line unless the next brief does one thing well: run the frozen 30-candidate agent tier at genuinely enforced effort, with calibration items excluded. Otherwise, wind down to a write-up.
