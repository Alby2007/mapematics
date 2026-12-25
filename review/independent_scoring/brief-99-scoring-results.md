# Brief 99: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `e0b0f30`.

## Verdict

**Full marks.**
- **The risk is closed.** The grid margin at (1/8, 3/10) is proved in Lean at the full 1/200 budget (`chenMarginD8_ge`), with per-column T₂ rows at resolution 1/400.
- **All four workstreams are complete,** in 2,629 lines against an estimate of about 2,700.
- **Frozen consistency theorems:** the per-column grid lemma rederives the frozen one, and so do the switched definitions and the distribution theorem.
- **The `_proved` instances** have no premises.

No count at X^{1/8} is claimed.

## Checks

| Check | Result |
|---|---|
| History linear from `06f0d1e`, no merges, 8 commits | yes |
| T0 (`1f5a7a2`): spec and Brief 98 scoring, byte-identical; no paper | yes (2 files) |
| Paper changed | no |
| Lean files | only additions (five new files plus the audit file) and the audit registries |
| Obligation baseline | additions only (0 removed). `STATUS.md` gains the `switchedDistributionGen_obligation` registry row (records check now 35 entries) |
| `lake build` | OK, 18757 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 99; 38 endpoints; gen_fidelity up to date |
| **`#print axioms`** (mine): `chenMarginD8_ge`, `switchedSum8_upper_proved`, `gridSum8_one_le` | all `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## Statements, read in the source

- **`switchedWGen_le_gridCol`** (via `#check`): the row family is `b : ℕ → ℕ → ℝ`, indexed by column. The hypotheses are per-column:
  - monotonicity on `range (K i)`;
  - a(i + 1) + b i (k + 1) ≤ 7/10;
  - a covering with t.2.1 ∈ piece (b i) x k.
  `gridSumCol_const` shows the frozen `gridSum` is the constant-row case, by `rfl`.
- **The T₁ grid:** a_i = (50 + i)/400 for 70 columns, so p₁ ∈ [1/8, 3/10); rows (120 + k)/400; column i has (113 − i)/2 rows.
- **The T₂ grid:** a_i = (120 + i)/400 for 14 columns, so p₁ ∈ [3/10, 134/400), which covers up to 1/3. Rows are (120 + i + k)/400 and start at the column's own a_i. Row 0 is p₁'s own box, so p₂ ≥ p₁ is covered, with no off-by-one. Column i has (43 − 3i)/2 rows. The coverings `cover8_zero` and `cover8_one` are proved in Lean.
- **`chenMarginD8_ge`:** 1/100 + 2·(3/4·F₀(2.994)·(½D₀⁸ + D₁⁸)) ≤ 2f₀(3.992) − ∫ F₀/t, with D₀⁸ = 578443/10⁶ and D₁⁸ = 27763/10⁶. It has no premises.
- **`switchedSum8_upper_proved`:** ½T₀ + T₁ ≤ X₁·V₁(x^{1/8})·2e^γ·(3/4·F₀(2.994)·(½D₀⁸ + D₁⁸) + η), eventually, with no premises. **The densities are the same `switchedDensity8`** used in `chenMarginD8_ge`, so the two link exactly in Brief 100.
- **`switched_upper_normalisedGen`** takes 1/10 ≤ α ≤ β, α ≤ 1/6, the distribution obligation, a positive lower bound on W_j, and the mass bound. It is discharged at (1/8, 3/10).

## Independent recomputation (mine, exact fractions)

- **The grid sums** from the definitions:
  - D₀⁸ = 0.57844236, under the proved 0.578443;
  - D₁⁸ = 0.02776292, under the proved 0.027763.
- **Grid margin** in margin units: 0.0064499 with the exact sums and 0.0064498 with the proved rationals. It clears 1/200, and matches Brief 98's evidence (0.00645).

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 | ~90% | yes |
| Per-column lemma with the frozen special case | ~80% | yes |
| Tables at 1/400, triangular T₂ | ~70% | yes |
| Grid margin at 1/200 | ~60% | yes |
| WS3 | ~65% | yes (β ≤ 1/3 dropped as unused, which is fine) |
| WS4 | ~60% | yes (consistency at 1/10 not done, which was optional) |
| All of WS1–WS4 | ~45% | yes |
| Scope guard or stall | ~40% | no |
| Lines 2,000–4,500 | | 2,629 |

## For Brief 100

The pieces now meet with no gaps:
- the sieve side, `chenMainSmall8_combined_proved`;
- the switched side, `switchedSum8_upper_proved`;
- the margin with grid densities, `chenMarginD8_ge`.

They share units (X₁·V₁(x^{1/8})·2e^γ) and the same density constants. **What remains:**
- `ChenDyadic8` (the weighted-sum positivity and the η budget);
- the exceptional set at the new parameters;
- the count `chenCount8_lower`.

The builder expects K₈ equal to Theorem 41's K. It has to be proved, not assumed.

## Paper

No change. Once Brief 100 lands, the paper will need Theorem 41's closing remark and possibly its statement revised: the exponent 1/10 → 1/8, if the count is stated at X^{1/8}.
