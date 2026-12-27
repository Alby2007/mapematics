# Brief 114: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `b7d7f38`.

## Verdict

**Full marks.** Computation only, as specified. The brief answered the question, and it also corrected an error in Brief 113's notes that I had let through. The answer: with the switched sums at ½ and the exact densities, 3/11 is reachable at lower-sieve level 4/7, but only with a positive margin of about 2·10⁻⁴ (a far smaller K). The same K needs level about 0.5746. No change of weighting helps. I confirmed the key numbers independently.

## Checks

| Check | Result |
|---|---|
| History | linear from `6997785`, 3 commits, 0 merges |
| T0 `765034c` | spec and Brief 113 scoring byte-identical (`cmp`); paper docx sha256 identical to the v60 Downloads copy; `9606a6c` only regenerated `FIDELITY_STATEMENTS.md` |
| Changed files | README, STATUS, INDEX, corrections, notes, FIDELITY_STATEMENTS, plus T0. No Lean, fingerprint or baseline change |
| `check.sh` | `PsiQ2 integrity checks passed`, `CHECK_EXIT:0` |

## Independent recomputation (mpmath quadrature, written by me, not the builder's script)

At β = α = 3/11 the margin is f₀(θ₁/α) − (α/θ₃)·δ₂ with δ₂ = ∫ from α to 1/3 of log((1 − 2a)/a)/(a(1 − a)) da, θ₁ = 4/7 − 1/1000, θ₃ = 499/1000, f₀(s) = log(s − 1)/s:

| Quantity | Mine | Builder |
|---|---|---|
| f₀ | 0.0418912 | 0.0418912 |
| switched term | 0.0416477 | 0.04166 |
| margin at (3/11, 4/7) | 0.000243 | ≥ 0.000229 (rigorous lower bound, n = 3200) |
| exact frontier at 4/7 | α = 0.272852 | ≈ 0.27285 |
| least level, positive margin | 0.571270 | 0.5713 |
| least level, full budget 1/200 | 0.574567 | 0.5746 |

I also reran `tmp/b114/check_exact.py` on the device. It shows the enclosure converging with n: at 10/37 the bound rises from 0.00442 (n = 100) to 0.00491 (n = 6400). That confirms the Brief 113 "exact" rows were artefacts of n = 100.

**My Brief 113 miss.** I did not recompute the 4/7 table in Brief 113 and said so. But I then put "about 0.267 in place of 3/11" into paper v60 without qualification. That number is the formal grid's; with exact densities the argument does reach 3/11 at 4/7. Corrected in v61 below.

## Not independently checked

- The grid 1/6400 with cover threshold 1 + 10⁻⁵ margin (≥ 0.0000934) and the grid-excess split.
- Levers 1 and 2 (β = α optimal, ν ≥ 1 forced). They are consistent with Brief 104's finding that S₂ is empty at β = α.
- Lever 3's switched-level curve.

## Against my expectations

| Prediction | Outcome |
|---|---|
| WS1 reproduces (~85%) | hit |
| Dominant term the switched bound (~60%) | hit (on the diagonal it is the only subtracted term) |
| L1 lowers the level (~35%) | miss: β = α optimal |
| L2 reaches ≤ 4/7 (~10%) | no |
| L3 crosses 4/7 at φ ≤ 0.55 (~50%) | miss: about 0.56 |
| L4 finds a source (~30%) | no |
| Some lever reaches ≤ 4/7 with switched at ½ (~15%) | **yes, at positive margin, through exact densities and a finer grid (a lever I did not list)** |
| No Lean change (~98%) | hit |

## Paper v61 (reviewer)

On the device, uncommitted for the next T0; Downloads `… 61.docx`; p. 25 render-checked; 0 nested sub/sup, 0 em dashes.
- The 4/7 sentence now says the argument still reaches 3/11 at θ = 4/7 with the exact densities, with a margin of only about 2·10⁻⁴ (much smaller K), and that the formal grid reaches only about 0.267.
- The least-level sentence now distinguishes x^{289/500} (formal grid, same K) from x^{0.5746} (exact densities, same K).
- §10: tag brief-114.
