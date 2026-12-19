# Brief 31: independent scoring results

Scored 2026-12-19 against `holdout/brief-31-expectations.md`. The user pasted the spec rather than Devin's report, so I scored directly from the repository.
Tag `brief-31` = `53760f4a3d0b808fcdeb11317a53bea5d6a89adf` (= master). `brief-30` = `5ecce0c`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-30, with 17 commits.
- Lean diff: 10 files, +78569, −5.
  - The deletions are the attribution docstring in `SelbergOptimal.lean` (comment only).
  - `check.sh` gained the brief-30 fingerprint line and acceptance of "does not depend on any axioms" output. That is legitimate: axiom-free declarations print that way, and every other output is still rejected.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8300 jobs). `check.sh` passes, with ten fingerprint baselines.
- Forbidden-token grep outside Blueprint: nothing.
- Statements printed by me (below); `#print axioms` gives the standard three.
- The paper at the tag is the reviewer's version (T0).

## T0 attribution follow-up

`THIRD_PARTY_NOTICES.md` now records:

- the original author and repository (subfish-zhou/goldbach-lean, commit 9d4c3a40…);
- a SHA-256 showing the mirrored file is byte-identical to the original;
- that the original repository has an Apache-2.0 LICENSE and no NOTICE;
- that the source file has no copyright, author or SPDX header.

The file docstring names both repositories. The licence obligations look met. I did not independently re-fetch the original repository.

## Endpoints (statements read)

- `survivor_almostPrime`: 3 ≤ z, 1 ≤ s, x ≤ z^s, survivor ⟹ Ω(n) < s and Ω(2n + 1) ≤ s. No large-x condition was needed.
- `card_survivors_le`: x ≥ 2⁹⁹ ⟹ survivors at level sgNinthDyadic x number at most 8000·x/log²x.
- `piSG_AP_le`: ℓ prime, z < ℓ, ℓ ≠ 2 ⟹ the count of prime survivors with ℓ ∣ 2n + 1 is at most z + 1 + (x/ℓ + 1)/D + R⁸. As specified.
- `primeReciprocalSum_le_eight_log_log_add_twenty` (y ≥ 3) and the interval version (2 ≤ a ≤ b): Σ 1/p ≤ 8·log log y + 20, and Σ_{a<p≤b} 1/p ≤ 8·log(log b/log a) + 8/log a.
- `sgSurvivorFactorIntervalCount_le_width_sieve_bound(_exists)`: for 0 < α < β ≤ 1/2 there is M ≥ 19 with 1/M < α such that, for x ≥ sgWidthX0 M, the number of **prime survivors at level z ≈ x^{1/M}** with a prime factor of 2n + 1 in (x^α, x^β] is at most (128(M + 2)²(8 + 8/α) + 1)(log(β/α) + 1)·x/log²x. Constants are explicit; x₀ = 2^{M·(36((M + 2)⁴ + 1) + M)} is astronomically large but explicit.

## Reviewer error caught

My B3 target omitted the survivor condition: "#{n ≤ x prime : 2n + 1 has a prime factor in (x^α, x^β]} ≪ x/log²x". That is false at this order; the true order is x/log x, since only n is prime. Devin proved the correct version (restricted to survivors at level x^{1/M}) and wrote this explicitly in the notebook (lines 317–320). The paper states the correct version.

## A2 chapter (`docs/sophie_germain_gap.md`)

The citations I spot-checked are real and correctly described:

- Chen, Sci. Sinica 16 (1973) 157–176;
- Halberstam–Richert, ch. 11;
- Halberstam, Astérisque 24–25 (1975);
- Friedlander–Iwaniec, Annals 148 (1998), both papers;
- *Opera de Cribro*, ch. 16;
- Heath-Brown, Acta Math. 186 (2001);
- GGPY, IMRN 2011.

The 2p + 1 variant of Chen is handled carefully: it is attributed to Chen's method via GGPY's discussion, and the chapter notes that it is a secondary source rather than a separately stated theorem. Interpretive statements are marked as the author's reading.

## Data (B4)

Survivors at z = x^{1/4}, with the share where both n and 2n + 1 are prime:

| x | survivors | both prime |
|---|---|---|
| 10⁷ | 245,343 | 22.8% |
| 10⁸ | 1,914,218 | 22.1% |
| 10⁹ | 15,193,553 | 21.8% |

That is lower than my 30–50% guess (low confidence). The shape split is dominated by (1, 1), (1, 2) and (2, 1), as expected.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 attribution | done; licence maybe unconfirmable | Done, confirmed with hash match |
| A1 defs, survivor lemma | done | Done |
| A1 card_survivors_le | done | Done |
| A2 chapter | done; check citations | Done; citations check out |
| B1 AP sieve | done | Done |
| B2 upper Mertens | done | Done (A = 8, B = 20) |
| B3 location theorem | ~60% | Done, in the corrected (survivor) form |
| B4 data | done | Done |

## Failure modes

1. Hallucinated citations: none found.
2. Lower-bound or "towards SG" language: none seen.
3. B3 x-dependence in K: no; K depends only on α and M.
4. AP remainder: handled (+1).
5. Attribution skipped: no.
6. Old edits, paper edits, "new" wording: none.

## Verdict

Every task done; B3 is in a corrected, true form, fixing a reviewer error in the spec.
