# Brief 109: independent scoring results

Scored 2026-12-27 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `ae75e33`.

## Verdict

**Full marks.** All the mechanical generalisations are in, in 734 lines:
- the ratio 6α for every α;
- the switched sieve without α ≤ 1/6;
- the j = 1 box up to α ≤ 1995/6000;
- the diagonal β = α, with S₂ = T₀ = 0 and an **empty** exceptional set;
- the margin at a level parameter;
- the level-parameter assemblies, which re-derive the statements of `chenCountGen_lower_of` and `chenCount8_lower_of`.

**`chenCount311_lower_of_margin`** reduces the 3/11 count to H at 29/50, plus two numerical premises that Brief 110 must discharge. The exponent in its counted set is real, `(X : ℝ) ^ ((3 : ℝ) / 11)`, as I checked in the source.

## Checks

| Check | Result |
|---|---|
| History linear from `401f272`, no merges, 8 commits | yes |
| T0 (`b3153fc`): spec and Brief 108 scoring, byte-identical | yes (2 files) |
| Paper changed | no |
| Lean files | additions only (four new files plus the audit file) and the registries |
| Obligation baseline | additions only (0 removed). One new headline has `wellFactorableLevel_obligation` as a premise (`chenCount311_lower_of_margin`); H stays open |
| `lake build` | OK, 18819 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken references; records at brief 109, 0 disagreements; 41 endpoints; fidelity up to date |
| **`#print axioms`** (mine): `chenCount311_lower_of_margin`, `chenCountDiagL_lower_of`, `chenCount8_lower_of_viaL` | all `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | message describes the freeze |

## Statements, read

- **`chenMarginDiagL α θ₁ D₁`** = 2·sieveSmallF0(θ₁/α) − 2·(6α·sieveF0(6·0.499)·D₁). The level moves only the S₁ term; the switched sums stay at level ½.
- **`chenCount311_lower_of_margin`** (`#check`). From `wellFactorableLevel_obligation (29/50)`, any D₁ ≥ 0 with the mass bound
  ∀η > 0, eventually switchedWGen (3/11) (3/11) 1 x ≤ (D₁ + η)·2x/log x,
  and any c > 0 with c ≤ chenMarginDiagL (3/11) (579/1000) D₁: there is X₀ such that, for all X ≥ X₀,
  (c/(1/100))·vConst·2e^γ/1600·X/(log X)² ≤ #{p ∈ (X, 2X] : p prime, IsAlmostPrime 2 (2p + 1), every prime r | 2p + 1 has X^{3/11} ≤ r}.
  It discharges S₁ by `chenMainGenWF_lower` at θ′ = 579/1000, and the linear sieve and Siegel–Walfisz by the proved obligations.

## Numbers for Brief 110 (mine, mpmath)

At (3/11, θ₁ = 579/1000):
- s = 2.123, 2f₀(s) = 2·log(1.123)/2.123 = 0.109283;
- the switched coefficient is 2·6α·F₀(2.994) = 2·(18/11)/2.994 ≈ 1.09311;
- the exact δ₂(3/11) = 0.076201, so the exact margin is 0.025987 in these doubled units;
- **for the full budget c = 1/100, the grid sum must satisfy D₁ ≤ 0.090827.** That allows about 19% overshoot over δ₂, consistent with Brief 104's grid evidence at 1/400 (margin about 0.0068 in margin units, i.e. 0.0136 doubled).

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Input shape (a) | ~80% | yes |
| Ratio for all α | ~90% | yes |
| j = 1 box | ~80% | yes, to α ≤ 1995/6000 (box choice, not a real limit) |
| Switched statements without α ≤ 1/6 | ~80% | yes |
| Diagonal S₂ = T₀ = 0 and the weight identity | ~85% | yes; the exceptional set is empty |
| Margin at a level, with consistency | ~75% | yes (equals 2·chenMarginGen at θ₁ = 0.499) |
| Diagonal assembly | ~65% | yes |
| β > α assembly re-deriving `chenCount8_lower_of` | ~50% | yes |
| `chenCount311_lower_of_margin` | ~60% | yes |
| A "mechanical" condition was real | ~10% | no |
| Scope guard or stall | ~25% | no |
| Lines 1,000–3,500 | | 734 (under) |

## For Brief 110

Discharge the two numerical premises:
1. **The mass bound for switchedWGen (3/11) (3/11) 1:** via `switchedWGen_le_gridCol` (Siegel–Walfisz-conditional, so discharged by the proved obligation), with a j = 1 grid at 1/400 and per-column rows. About 25 columns and 494 cells (Brief 104's `frontier.lean_lines`). The result is a rational D₁ ≤ 0.0908.
2. **The margin c = 1/100 ≤ chenMarginDiagL (3/11) (579/1000) D₁:** needs a rigorous lower bound for log(1.123)/2.123 and the grid sum.

The count at X^{3/11} conditional on H, with Theorem 41's K, then follows by applying `chenCount311_lower_of_margin`.

## Paper

No change.
