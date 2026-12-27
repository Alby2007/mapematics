# Brief 115: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `bf848e6`.

## Verdict

**Full marks.** Computation and scoping only, as specified, with the constants stated honestly. The builder also caught an error in my spec: "25 columns and 494 cells" are Brief 110's 3/11 grid figures, not Theorem 41's. Theorem 41's grid has 80 columns and 2,887 cells. My exact-density recomputation matches the builder's frontier to about 10⁻⁵.

## Checks

| Check | Result |
|---|---|
| History | linear from `b7d7f38`, 2 commits, 0 merges |
| T0 `2d1ca97` | spec and Brief 114 scoring byte-identical (`cmp`); paper docx sha256 identical to the v61 Downloads copy |
| Changed files | README, STATUS, INDEX, notes, plus T0. No Lean, fingerprint or baseline change; corrections unchanged |
| `check.sh` | `PsiQ2 integrity checks passed`, `CHECK_EXIT:0` |

## Independent recomputation (my own mpmath quadrature)

Chen's coefficients, θ = 499/1000, β just above (1 − α)/3. The margin is f₀(θ/α) − ½∫_α^β α dt/((θ − t)t) − (α/θ)(δ₁/2 + δ₂), with δ₁ = ∫_α^β log((1 − a − β)/β)/(a(1 − a)) da and δ₂ = ∫_β^{1/3} log((1 − 2a)/a)/(a(1 − a)) da. Full budget 1/200, and K_c/K = 200·margin.

| Quantity | Mine | Builder |
|---|---|---|
| frontier, full constant | 0.141554 | 0.14156 |
| frontier, 0.2 K | 0.149415 | 0.14942 |
| frontier, positive margin | 0.151297 | 0.15130 |
| margin at 13/96 | 0.00792 (exact density) | grid 0.0050739 rigorous (the grid costs about 0.0028) |
| margin at 3/20 | 0.000693 | notes §56 ≥ 0.000265 (coarser rigorous enclosure) |

The near-boundary β: the margin decreases in β, so the frontier sits at the admissibility edge α + 3β > 1. This is consistent with the §56 evidence table.

## Not independently checked

- The route (G) grid rows (cells, columns, rigorous margins at 1/7, 7/48, 13/88, 13/94, 7/47).
- The Lean cost model (about 250 + 7 lines per column, from three timed files) is an estimate, and the builder says so.
- The mathlib lemma names. They are plausible; they will be checked when a Lean brief uses them.

## Against my expectations

| Prediction | Outcome |
|---|---|
| WS1 reproduces (~85%) | hit, plus a correction of my spec's cell count |
| Positive-margin frontier 0.1505–0.152 | hit, 0.1513 |
| At 0.2 K, α about 0.147 | 0.1494, higher than I guessed |
| ≤ 2,000 cells: 1/7 (~55%) | hit, 1/7 at 0.20–0.26 K |
| ≤ 10,000 cells: 0.146–0.148 | hit, 13/88 ≈ 0.1477 at 0.03 K, or 7/48 at 0.22 K |
| 3/20 within 10,000 cells (~15%) | no |
| mathlib monotone Riemann lemmas (~80%) | hit (`AntitoneOn.integral_le_sum` and relatives) |
| Integral route 3–6 briefs (~60%) | 5–8 estimated, partly a miss |

## The options, as I read them

- **1/7 at about 0.26 K with existing lemmas (1 brief).** Gains 0.0074 over 13/96, at a quarter of the constant. Cheapest real improvement.
- **7/48 at about 0.22 K (1–2 briefs, a new cover-threshold instance, about 1,250 lines of grid).** Gains 0.0104 at a similar constant. Best value.
- **13/94 at the full constant K (1–2 briefs).** Gains only 0.0029, but keeps K. It is the only option that improves Theorem 41 without weakening anything.
- **The integral route (5–8 briefs).** Reaches 0.1415 at full K or 0.149 at 0.2 K, but needs a second-order quadrature lemma as well. Poor value now.

## Paper

No change this round (nothing formalised).
