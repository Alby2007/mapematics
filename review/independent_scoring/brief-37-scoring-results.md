# Brief 37: independent scoring results

Scored 2026-12-20 against `holdout/brief-37-expectations.md`.
Tag `brief-37` = `c1446c7bda2cb7a02c2845856bb3c064a7a0fc9c` (= master). `brief-36` = `9dfc692`, unmoved.

## What I checked myself

- Fresh fetch and checkout, after Devin pushed on request. History is linear from brief-36.
- Lean diff: 6 files, **0 deletions**. The two new source files are `SmallRange.lean` (133 lines) and `AllX.lean` (213 lines). Outside Lean, there were 4 deleted lines in the notebook.
- Forbidden-token grep on the added Lean source lines: nothing.
- Rebuilt independently: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8328 jobs). `check.sh` passes.
- The paper at the tag is the reviewer's version.
- I ran `#check` myself:
  - `piSG_le_half_add`, `piSG_le_sixth_add` and `piSG_le_tenth_add`: π_SG(x) ≤ x/2 + 2, x/6 + 3 and x/10 + 6. Each holds for **every** natural x.
  - `piSG_le_200_of_two_le`, `…150…`, `…110…` and `…100…`: 2 ≤ x ⟹ π_SG(x) ≤ Cx/log²x.
  - Each starts at x ≥ 2 and switches to the counting bound below the stated cutover (2^24, 2^24, 2^35 and 2^44). That covers failure mode 2.
- `#print axioms` gives the standard three for the endpoints I sampled (100, 110, 200 and the x/10 bound).
- `piSG_le_20000_of_two_le` (in Reciprocals.lean) is unchanged.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 | done | Done |
| 1a x/2 + 2 | ~95% | Done |
| 1b x/6 + 3 | ~85% | Done |
| 1c x/10 + 6 | ~65% | Done (`interval_cases` on residues) |
| 200 all-x | ~90% | Done |
| 150 all-x | ~85% | Done |
| 110 all-x | ~65% | Done |
| ~100 all-x | ~40% | **Done: exactly 100**. The worst piece is 96.5 against the reviewer's 96.4 |

## Process

- No stalls, and one commit per endpoint.
- The tag was initially created only locally. It was pushed on request and verified with `ls-remote`.
- A scratch file was briefly written in the system temp folder, which breaks the new constraint 6. Devin deleted it immediately and said so; later scratch files went to the gitignored `lean/.lake/scratch`. This is a minor note.

## Verdict

Full marks. The constant valid for every x ≥ 2 went from 20000 to 100, using elementary counting below 2^44 and Brief 36's denominator bound above it. The method's floor is about 90, set by the sieve's own peak between 2^40 and 2^60. This line of work is close to exhausted without new mathematics, such as the p = 3 refinement of D or a sharper error term.
