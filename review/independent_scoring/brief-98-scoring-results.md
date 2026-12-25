# Brief 98: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `06f0d1e`.

## Verdict

**Full marks.** The sieve side is machine-checked for general (α, β), with the hypotheses stated directly:
- `chenMainGen_lower`;
- `chenSmallGen_upper`;
- `chenMainSmallGen_combined`;
- the margin link `two_chenMarginGen_eq`.

**Instantiated and checked:**
- **at (1/8, 3/10),** with unconditional `_proved` forms;
- **at the frozen parameters,** where it re-derives the frozen statements exactly.

**Size:** 1,020 lines against an estimate of about 1,100.

**The optional WS5 ran,** and it is the most useful thing in the brief for Brief 99. The frozen grid scheme fails at 1/8, and per-column T₂ rows fix it.

## Checks

| Check | Result |
|---|---|
| History linear from `4a457a7`, no merges, 7 commits | yes |
| T0 (`c65c212`): spec and Brief 97 scoring, byte-identical; no paper | yes (2 files) |
| Paper changed | no |
| Lean files | only additions (`ChenParamsGen`, `ChenMainTermsGen`, `ChenSmallTermGen`, the audit file) plus the audit registries |
| Obligation baseline | additions only (0 removed) |
| `lake build` | OK, 18745 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 98; 38 endpoints; gen_fidelity up to date |
| **`#print axioms`** (mine): `chenMain8_lower_proved`, `chenSmall8_upper_proved`, `chenMainSmall8_combined_proved` | all `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## Statements, read by `#check`

- **Anchors** (`rfl`): `S1Gen (1/10) = S1` and `S2Gen (1/10) (997/3000) = ChenSmallTerm.S2`. The definitions are the frozen ones with x^{1/10} replaced by x^α and x^{997/3000} by x^β.
- **`chenSmallGen_upper`** takes both obligations and the hypotheses 0 < α < β, α + β ≤ 499/1000 and 499/1000 ≤ 6α. **The last is right:** the piece levels u = (θ − t)/α are at most (θ − α)/α, which is at most 5 exactly when θ ≤ 6α.
- **`chenMainSmall8_combined_proved`:** eventually X₁·V₁(x^{1/8})·2e^γ·(2f₀(3.992) − ∫_{1/8}^{3/10} F₀((0.499 − t)·8)/t dt − η) ≤ 2·S1Gen − S2Gen. It has no premises.
- **`chenMainSmallGen_tenth`** reproduces `chenMainSmall_combined`'s statement exactly: 499/100, the integrand 499/100 − 10t, and the frozen S1 and S2.
- **`bracket8_ge`:** the bracket at (1/8, 3/10) exceeds twice the switched part by at least 1/100. That is `chenMargin8_ge` in doubled units.

## WS5, re-run by me (`grid8_evidence.py`)

It reproduces the reported table:
- **The frozen scheme at 1/10:** the margin with grids is 0.00873, against an exact 0.0166. That is consistent with the frozen 1/200 budget.
- **At 1/8 with the frozen scheme:**
  - resolution 1/200: −0.0000437 (fails);
  - 1/400: 0.00251;
  - 1/800: 0.00376.
- **At 1/8 with triangular (per-column) T₂ rows:**
  - 1/200: 0.00364;
  - 1/400: 0.00645;
  - 1/800: 0.00782.

**The diagnosis is right.** The shared T₂ rows nearly double δ₂: D₁ = 0.0455 against δ₂ = 0.0227 at 1/200. Starting each column's rows at its own a₁ removes most of that. The δ₁ and δ₂ values match my Brief 97 computation (0.548480 and 0.0226662).

**For Brief 99:** triangular rows at 1/400 keep the margin above the 1/200 budget (0.00645). That needs a generalised `switchedW_le_grid` in a new file, since the frozen one cannot be edited. The fallback is to keep the frozen scheme at 1/400 with a smaller η budget, which gives a smaller K.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 | ~90% | yes |
| WS2 general and 1/8 | ~80% | yes |
| WS3 general and 1/8 | ~70% | yes |
| WS4 and the margin link | ~75% | yes |
| Consistency at 1/10 | ~75% | yes, all three |
| Fallback used | ~15% | no |
| WS5 run | ~55% | yes |
| Frozen grid positive at 1/200 at 1/8 | ~40% | no (−0.00004) |
| Positive at a finer resolution | ~75% | yes |
| Stall | ~15% | no |
| Lines 900–1,800 | | 1,020 |

## Paper

No change. The next T0 commits only the Brief 99 spec and this file.
