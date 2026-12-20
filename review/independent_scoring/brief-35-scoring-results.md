# Brief 35: independent scoring results

Scored 2026-12-20 against `holdout/brief-35-expectations.md`.
Tag `brief-35` = `c609e1d06351a189a13ef2188d9c38a080038fee` (= master). `brief-34` = `f3ff5db`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-34.
- Lean diff: 4 files, **0 deletions**. `ThresholdBounds.lean` gained 987 lines; the rest is `AxiomAudit.lean`, `check.sh` and `FINGERPRINT_brief35.txt`. Outside Lean, the 98 deleted lines are regenerated CSVs (27/27 and 29/29 swaps), notebook edits and the script extension.
- Forbidden-token grep on the added Lean source lines: nothing.
- Rebuilt independently: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8324 jobs). `check.sh` passes.
- The paper at the tag is the reviewer's version. The committed continuation spec is the **revised** one, with the truncated intervals in 2(b).
- I ran `#check` and `#print` myself:
  - `piSG_le_80_of_two_pow99_le`: x ≥ 2^99 gives π_SG(x) ≤ 80x/log²x.
  - `piSG_le_40_of_two_pow160_le`: x ≥ 2^160 gives π_SG(x) ≤ 40x/log²x.
  - `piSG_le_30_of_two_pow256_le`: x ≥ 2^256 gives π_SG(x) ≤ 30x/log²x.
  - `piSG_le_of_fixed_dyadic_interval`: 32 ≤ k, 99 ≤ a < b, 2^a ≤ x < 2^b and fixedDyadicIntervalConstant k a b ≤ C give π_SG(x) ≤ Cx/log²x.
  - `fixedDyadicIntervalConstant k a b` = (b log 2)²/D_k + ((2^k)²(2 log 2^k + 1)⁵ + 2^k + 1)·(b log 2)²/2^a. This is an explicit formula with nothing hidden. It uses (b log 2)² in the error term as well, a little lossier than needed. That is why the cover has seven pieces instead of three: 32 on [99, 104) in three steps, 33 on [104, 128) in three steps, and 40 on [128, 160).
- `#print axioms` gives the standard three for all three endpoints. The old 8000 and 20000 theorems are untouched.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 | done | Done; the notebook pointers are fixed and the 2^8192 entry is marked superseded |
| A: 80 at 2^99 | ~85% | Done |
| A: 40 at 2^160 | ~90% | Done |
| A: 30 at 2^256 | ~90% | Done |
| B1: odd sum with linear term | ~75% | **Not done** |
| B2: clean /4 | ~70% | **Not done** |
| C ≤ 40 at 2^128 | ~75% (raised to ~85% after the continuation) | **Not done** |
| C ≤ 50 at 2^99 | ~50% | Not done |
| /3 stretch | ~20% | Not done |
| Data | done | Done; the linear coefficient is 0.663 at 2^27 |

## Assessment

Part A is clean, and its interval package is reusable. Part B was not attempted in Lean, even though the continuation gave a complete elementary route: odd harmonic bound, truncated weighted sum, hyperbola, then the even-part recurrence. The route was checked numerically and its endpoint was corrected before Devin resumed. The report gives no reason for stopping, and no partial lemmas were committed. The notebook does say plainly that Part B is a route and not a theorem, so there is no overclaim.

My predictions for Part B were too high. I expected an elementary real-analysis argument to go through in the same session as the instances. The integral comparisons in Lean, with real-valued y and floors, are probably the costly part.

## Failure modes

1. Thresholds that secretly need more: no. Each interval piece has explicit bounds, and above 2^160 the 80 result falls back on the 40 result.
2. Heuristic stated as theorem: no.
3. Old statements changed: no.
4. "New" wording, paper edits, posting: none.

## Verdict

Part A is complete. The best results at the low end are now 80 from 2^99, 40 from 2^160, 30 from 2^256, 24 from 2^512 and 20 from 2^1024. Part B carries over unchanged. Its route is fully specified, so the next brief can be Part B alone, broken into lemma-sized steps.
