# Brief 100: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `72e7167`.

## Verdict

**Full marks.** The X^{1/8} arc (Briefs 97–100) is complete. `chenCount8_lower` has no premises and uses only the standard axioms. Its constant is K₈ = vConst·2e^γ/1600, equal to Theorem 41's K. **The factor-size condition is written out in the statement itself,** with a real exponent `(X : ℝ) ^ ((1 : ℝ) / 8)`. A companion statement unfolds Ω. The exceptional-set estimate is its own theorem, and the comparison chain with the earlier counts is proved. The builder's fresh-clone build passed on its third run; the first two runs failed on transient file reads, a recurring environment issue, not a source error.

## Checks

| Check | Result |
|---|---|
| History linear from `e0b0f30`, no merges, 8 commits | yes |
| T0 (`709d955`): spec and Brief 99 scoring, byte-identical; no paper | yes (2 files) |
| Paper changed | no |
| Lean files | only additions (`ChenDyadic8`, `ChenException8`, `ChenCount8`, `SanityChen8`, the audit file) and the audit registries |
| Obligation baseline | additions only (0 removed) |
| `lake build` (my clone) | OK, 18767 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 100; **39 endpoints**; gen_fidelity 132 mapped, up to date |
| **`#print axioms`** (mine): `chenCount8_lower`, `chenCount8_chain` | `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## The headline, by `#check`

```
chenCount8_lower : ∃ X₀, ∀ X ≥ X₀,
  vConst * (2 * Real.exp γ) / 1600 * ↑X / Real.log ↑X ^ 2 ≤
    ↑{p ∈ Finset.Ioc X (2 * X) |
        Nat.Prime p ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r, Nat.Prime r → r ∣ 2 * p + 1 → ↑X ^ (1 / 8) ≤ ↑r}.card
```

- **The exponent is real.** The source writes `(X : ℝ) ^ ((1 : ℝ) / 8)`. The `#check` display drops the type ascription, but this is rpow, not natural division.
- **`chenCount8_lower_omega`** has the same statement with `2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2`, so multiplicity is visible.
- **`chenCount8_chain`:** for X ≥ 1, chenCount8 ≤ chenCountExp2 ≤ chenCountExp ≤ chenCountRough ≤ chenCount.
- **K₈ = K.** The η budget is 1/100 − 1/400 − 1/400 = 1/200, as in the frozen chain, and V₁(x^{1/8}) ≥ vConst/log x needs only 1 < x^α ≤ x.
- **The exceptional set:** `card_dyadicExc8_le`, (4x + 1)/(⌈x^{1/8}⌉ − 1), and `exc8_small`. Both are unconditional, with no sieve input.
- **Sanity:** chenCount8 10 = 3. By hand: p ∈ {11, 13, 17, 19} gives 2p + 1 ∈ {23, 27, 35, 39}. 27 = 3³ is excluded, and 10^{1/8} < 2 allows every factor. Count 3.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 assembly | ~85% | yes |
| V₁ lower bound, same vConst | ~85% | yes, with the frozen one rederived |
| WS2 | ~95% | yes |
| Explicit headline | ~80% | yes |
| K₈ = K | ~65% | yes |
| Ω form | ~90% | yes |
| Chain and derived bounds | ~90% | yes |
| Endpoint rederived | ~90% | yes |
| Fresh clone, both exits 0 | ~60% | yes, after two transient read failures |
| Stall | ~10% | no |
| Lines 600–1,500 | | 787 |

## The arc in summary

| Brief | Lines | What it proved |
|---|---|---|
| 97 | 777 | the general margin, exact at 1/10; at 1/8 it is ≥ 1/200 |
| 98 | 1,020 | the sieve side, general and at 1/8 |
| 99 | 2,629 | the switched side; per-column grids; the grid margin at the full budget |
| 100 | 787 | assembly, exceptions, `chenCount8_lower` |

The total is about 5,200 lines against the plan's estimate of about 5,400. The factor size rose from X^{1/10} (and the subtraction route's 103/1000) to X^{1/8}, with no loss in the constant and no new analytic input.

## Paper v54 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 54.docx`, and pp. 22–23 render-checked; 0 nested sub/sup; 0 em dashes.
- **Theorem 41:** "each at least X<sup>1/10</sup>" becomes "each at least X<sup>1/8</sup>". K and X₀ are unchanged.
- **The proof sketch** gains: Chen's parameters (Theorems 36–39) give the X<sup>1/10</sup> count. The X<sup>1/8</sup> count runs the same weights at x<sup>1/8</sup>, y = x<sup>3/10</sup>, with estimates proved for general exponents, the constant comparison re-proved, finer switched grids, and the same margin budget, so the same K.
- **The closing remark:**
  - the size condition is now X<sup>1/8</sup>;
  - the size condition is the sifting level;
  - Chen's parameters sift at x<sup>1/10</sup>, and the X<sup>1/8</sup> count implies that one with the same K;
  - the subtraction sentence (103/1000) and the now-redundant "reaches x<sup>1/8</sup>" sentence are removed;
  - the 0.15, x<sup>1/4</sup>, Green–Tao and x<sup>4/7</sup> sentences are kept.
- **§10:** `chenCount8_lower`, `chenCount8_lower_omega` and `chenCount8_chain` are listed first. The X<sup>1/10</sup> names are relabelled "the count with factors at least X<sup>1/10</sup>".

**For the next brief:** v54 changes Theorem 41's printed statement, so after T0 `FIDELITY_STATEMENTS.md` will be stale and the fidelity check will fail. The map should give `chenCount8_lower` (and `_omega`) the role *statement* under Theorem 41, and move the 1/10 count declarations to *supporting* or *consequence*. The Theorem 41 verdict should then be re-checked: exact, with X<sup>1/8</sup>.

**Housekeeping (Alby's call):** `tmp/fresh-100` (about 12 GB) is still on the device.
