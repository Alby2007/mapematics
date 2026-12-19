# Brief 26: independent scoring results

Scored 2026-12-19 against `holdout/brief-26-expectations.md`.
Tag `brief-26` = `2d3b833563f5acc71ffb93ed10a92aa25122b9bb` (= master). `brief-25` = `b85daf7`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-25.
- Lean diff: 9 files, +16694, **0 deletions**.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (7800 jobs). `check.sh` passes, with five fingerprint baselines.
- Forbidden-token grep outside Blueprint: nothing new.
- `#print axioms` run by me on `configMax_eq_candidates`, `familyB_wins_iff_of_index_two`, `familyB_wins_of_sg_prime_le`, `no_tie_of_index_two` and `infinite_sophieGermain_of_forall_sgCondition`: standard three only.
- Paper at the tag is the reviewer's version (T0).

## Definitions inspected

- `familyAPrime q = 2·q·primeIndex q + 1`. `primeIndex_spec` says it is prime, the index is positive, and the index is minimal. It is defined by `Nat.find`, so existence is proved, not assumed.
- `IsFamilyBCandidateWitness q j ℓ` = ℓ prime, q < ℓ, 2ℓj + 1 prime, 2ℓj + 1 < familyAPrime q. The candidate theorem picks the least such ℓ for each 0 < j < k. Nothing assumes that the next Sophie Germain prime exists.
- The index-6 certificate uses the endpoint `6q − 70` = 6q − 2(6² − 1). Correct.
- The natural-number subtractions (2q − 7 with q ≥ 29; kq − 2(k² − 1) with q ≥ 12, k ≤ 6) do not truncate in the stated ranges.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T1 finite candidate theorem | done | Done (disjunctive form, equivalent to the max rule given IsConfigMax) |
| T2 index-2 iff, q ≥ 29 | done | Done, with no-tie and the q = 7, 13 checks |
| T3 general k, j = 1 | k ≤ 6 likely; all k ~35% | k ≤ 6 done, uniform q ≥ 12; all k analysed, not formalised |
| T4 data | matches the reviewer's 10⁶ run; likely 10⁷ | **10⁷ reached**: A wins with k ≥ 2 only at 7 and 13; j ≥ 2 never wins; no ties; minimum margin 2.60% at q = 7; ratio record past 29 is 53/80 at q = 43; max k = 117. All consistent with the reviewer's data |
| T5 ties | partial at best | Partial: within-family separations proved; the mod-9 argument for Sophie Germain-pair cross ties is documented only; the general case is open |
| T6 hardness reduction | done | Done; the mod 15 argument as specified |
| T7 audit | done | Done |

## Failure modes

1. Assumed bound on ℓ or existence of the next Sophie Germain prime: no.
2. Parity off by one: no (2q − 7 and 2q − 5 endpoints).
3. "A wins only at SG ∪ {7, 13}" stated as a theorem: no, it is data in the docs.
4. Weaker T6: no, it proves `Set.Infinite` with the correct congruence.
5. Old edits, paper edits, "new" wording: none.

## Verdict

Everything required is done; the T3 all-k stretch is partial and T5 is partial, as predicted. The transition question now has a proved finite candidate rule, an exact proved criterion for index 2, a proved sufficient criterion for indices up to 6, and data to 10⁷.
