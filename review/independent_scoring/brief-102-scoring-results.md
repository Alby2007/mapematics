# Brief 102: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `8a55a11`.

## Verdict

**Full marks.** Both counts are machine-checked with no premises:
- `chenCount1396_lower`: factors ≥ X^{13/96}, with Theorem 41's K;
- `chenCount8b_lower`: factors ≥ X^{1/8}, with (3/2)·K.

**The general assembly** with the budget as a parameter (`chenCountGen_lower_of`) is proved. It rederives Brief 100's `chenCount8_lower_of` exactly.

**The audit-fix commit** is a correct, disclosed repair before the freeze (a stray axiom-audit line taken from a docstring), not a rewrite. Level-½ work ends here, as planned.

## Checks

| Check | Result |
|---|---|
| History linear from `c2b0d0f`, no merges, 9 commits | yes |
| T0 (`b450c06`): spec, Brief 101 scoring, paper v55 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean files | additions only, plus `AxiomAudit.lean` and `scripts/obligation_audit.lean` (registries) |
| Obligation baseline | additions only (0 removed) |
| `lake build` | OK, 18789 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 102; 41 endpoints; gen_fidelity 136 mapped, up to date |
| **`#print axioms`** (mine): `chenCount1396_lower`, `chenCount8b_lower` | both `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## The headlines, by `#check`

- **`chenCount1396_lower`:** vConst·(2e^γ)/1600·X/(log X)² ≤ #{p ∈ Ioc X (2X) | p prime ∧ IsAlmostPrime 2 (2p + 1) ∧ ∀ r prime, r ∣ 2p + 1 → X^{13/96} ≤ r}. In the source the exponent is `(13 : ℝ) / 96`.
- **`chenCount8b_lower`:** 3/2·(vConst·(2e^γ)/1600)·X/(log X)² ≤ the same set with X^{1/8}.
- **`chenCount8_lower_of_gen`** has exactly the statement of Brief 100's conditional count. The general assembly is the one Brief 100 proved.

## Independent recomputation (mine)

- **The T₁ and T₂ grid sums at 13/96,** from the table definitions in exact fractions:
  - **T₁:** 62 columns from max(13/96, (54 + i)/400), with rows capped at (2001/2000 − a_i)/2. D₀ = 0.53951448, under the proved 0.5395146.
  - **T₂:** 18 columns to 2001/6000, with rows from each column's own a_i. D₁ = 0.04159843, under the proved 0.0415985.
- **The margins** (mpmath):

  | | exact `chenMarginGen` | grid margin with the proved D's | needed |
  |---|---|---|---|
  | (13/96, 29/100) | 0.0076326 | 0.0050739 | 0.005 |
  | (1/8, 147/500) | 0.0122188 | 0.0075912 | 3/400 = 0.0075 |

  Both clear their budgets. The 13/96 one is tight (1.5% slack), as the frontier predicted.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| General assembly | ~80% | yes |
| Consistency with `chenCount8_lower` | ~75% | yes |
| Cover lemma at 2001/2000 | ~85% | yes |
| 13/96 with the same K | ~65% | yes |
| 1/8 with K₈′/K ≥ 1.3 | ~55% | yes, exactly 3/2 |
| WS3 deferred | ~30% | no |
| Stall | ~15% | no |
| Lines 2,200–4,500 | | 3,969 |

## Paper v56 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 56.docx`, and pp. 22–23 render-checked; 0 nested sub/sup; 0 em dashes.
- **Theorem 41:** "each at least X<sup>1/8</sup>" becomes "each at least X<sup>13/96</sup>". K and X₀ are unchanged.
- **The proof sketch:** the formal count runs at x<sup>13/96</sup>, y = x<sup>29/100</sup>, with the general sieve and switched estimates and the general assembly with the budget as a parameter; the margin keeps the same budget, so the same K.
- **The remark:**
  - the size condition is X<sup>13/96</sup>;
  - it implies the X<sup>1/8</sup> and X<sup>1/10</sup> counts with the same K;
  - at X<sup>1/8</sup> with y = x<sup>147/500</sup> the constant is 3K/2;
  - x<sup>13/96</sup> is the largest exponent with the full budget at the formal proof's grid resolution;
  - the 0.15/0.158/0.139 sentence is kept.
- **§10:** lists `chenCount1396_lower`, `_omega` and `chenCount1396_chain` first, then the X<sup>1/8</sup> names including `chenCount8b_lower`.

**For Brief 103's T0:** v56 changes Theorem 41's statement again. After T0 the fidelity check will fail until the map gives `chenCount1396_lower` and `_omega` the role *statement*, moves `chenCount8_lower` and `_omega` to *consequence*, and regenerates the catalogue.
