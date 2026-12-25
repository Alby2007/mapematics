# Brief 97: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `4a457a7`.

## Verdict

**Full marks.**
- **The fidelity anchor is proved:** the general margin reduces exactly to Brief 73's, `chenMarginGen_tenth`, for every ε.
- **The constant comparison at α = 1/8 is proved:** `chenMargin8_ge : 1/200 ≤ chenMarginGen (1/8) (3/10) (1/1000)`, in 644 lines against `ChenMargin.lean`'s 2,411.
- **The audit and the three-brief plan** are concrete, and they name the one real risk: the switched density grids in Brief 99.

Nothing about X^{1/8} is claimed.

## Checks

| Check | Result |
|---|---|
| History linear from `e4a9862`, no merges, 8 commits | yes |
| T0 (`e5a2903`): spec, Brief 96 scoring, paper v53 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean files | only additions (`ChenMarginGeneral.lean`, `ChenMargin8.lean`, the audit file) plus the audit registries; no existing theorem file modified |
| Obligation baseline | additions only (0 removed lines) |
| `lake build` | OK, 18737 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records check at brief 97; 38 endpoints; gen_fidelity up to date |
| **`#print axioms`** (mine): `chenMargin8_ge`, `chenMarginGen_tenth` | both `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## The definitions, read in the source

- **The margin:** chenMarginGen α β ε = f₀((1/2 − ε)/α) − ½∫_α^β F₀((1/2 − ε − t)/α)/t dt − 6α·F₀(6(1/2 − ε))·(½δ₁(α, β) + δ₂(β)).
- **The densities:** `chenDelta1Gen` and `chenDelta2Gen` generalise Brief 73's δ₁ and δ₂. They agree with them at (1/10, 1/3 − ε) by `rfl`.
- **The definition is uniform:** it is not split by cases on α.
- **The reduction** `chenMarginGen (1/10) (1/3 − ε) ε = chenMargin ε` is a real identity. The coefficient 6α equals 3/5 at α = 1/10, and the S₂ argument (1/2 − ε − t)/α equals 5 − 10ε − 10t.

## Independent evaluation (mine, mpmath, 30 digits)

At (1/8, 3/10, 1/1000):
- **Main term:** f₀(3.992) = log(2.992)/3.992 = 0.2745346. This is the [2, 4] branch, as the builder says.
- **S₂:** with every F₀ argument in [1.592, 2.992], F₀ = 1/u, and the integral is 0.3773596. This equals the builder's closed form log(4488/995)/3.992 to 30 digits.
- **The densities:** δ₁ = 0.5484803 and δ₂ = 0.0226662.
- **M = 0.0114794,** matching the builder's script value exactly. The Lean bound 1/200 (with rational bounds giving 0.00964) is consistent.

**The constraints:** α + 3β = 41/40 ≥ 201/200, and α + β = 17/40 ≥ 2/5.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 audit with a credible plan | ~85% | yes |
| Most of the chain hard-coded | ~85% | about a third named a parameter; the builder classes all of it as mechanical, except the density grids and the grid-based margin |
| General margin defined | ~85% | yes |
| Reduction proved exactly | ~65% | yes, for every ε |
| Margin at 1/8 in Lean | ~55% | yes |
| c₈ ≥ 1/200 | ~35% | yes |
| β₈ near 7/24 rather than near 1/3 | ~65% | in between (3/10), a sensible choice for the numerology slack |
| Stall or scope guard | ~35% | neither |
| Lines | 1200–3500 | 644 + 133, well under |
| Two or three further briefs | ~60% | three (98–100) |

My reasoning that F and f stay on their simple branches at 1/8 was right, and is why WS2 came out at about a quarter of the size of `ChenMargin.lean`.

## The risk carried forward

The real constant of the endpoint is fixed by the margin computed with the **grid** densities, not by `chenMarginGen` itself. At 1/10 the grid bounds overshot by about 15%. At 1/8, chenMarginGen is 0.0115 against 0.0166 at 1/10, about 31% less room. **Brief 99 must settle this first,** before building the window convolution on it, with a finer or non-uniform grid if needed.

## Paper

No change, as planned. The next T0 commits only the Brief 98 spec and this file.
