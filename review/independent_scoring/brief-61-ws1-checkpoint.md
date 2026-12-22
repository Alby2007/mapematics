# Brief 61, WS1 checkpoint: reviewer rebuild

Done 2026-12-22 from a fresh fetch at `master` = `333c8fb` (not tagged). `brief-60` = `c05f299`, unmoved.

## Checks

- History is linear from `brief-60`. Diff: 5 files, +1626 / −1.
  - The one deletion is a paper line from the earlier reviewer-side commit `cbcc4e5`.
  - `briefs-38-60-recheck.md` was committed byte-for-byte unchanged.
- The added Lean lines contain no `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `set_option`, skipKernel or `axiom`.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18574 jobs). `check.sh` exits 0, and all frozen baselines (2898 entries) are unchanged.
- Definitions, as printed by `#print`:
  - `perronIntegrand y s = exp(−s·log y)/s`, that is y^{−s}/s;
  - `perronMean y α T = (∫_{−T}^{T} perronIntegrand y (α + it) dt)/(2π)`.

  The second is (1/2πi)∫_{α−iT}^{α+iT} y^{−s}/s ds after ds = i dt. This is correct.
- Statements, as printed by `#check`:
  - `perron_lemma`: 0 < y, y ≠ 1, 0 < α, 1 ≤ T ⟹ ‖perronMean − 1_{y<1}‖ ≤ 2·exp(−α log y)/max(1, T|log y|);
  - `perronMean_one_sub_half`: ‖perronMean 1 α T − 1/2‖ ≤ α/(πT);
  - `perronMean_norm_le_right_small`: ‖perronMean‖ ≤ 2y^{−α}/π, as specified.
- `#print axioms` gives the standard three for `perron_lemma` and `perronMean_one_sub_half`.
- Numerical sanity check (trapezoid rule, 2·10⁶ points):
  - grid y ∈ {0.2, 0.7, 0.95, 0.999, 1.001, 1.05, 1.5, 5}, α ∈ {0.05, 0.5, 2}, T ∈ {1, 3, 20, 200};
  - the largest value of lhs/rhs is 0.43, so the constant 2 is honest and not wildly loose;
  - at α = 0.1 and T = 200: perronMean is 0.998 at y = 0.5, 0.002 at y = 2, and 0.4998 at y = 1, against arctan(T/α)/π = 0.4998.

## Notes

- The new Perron declarations are not yet in `AxiomAudit.lean` (still 3086 entries) or in a fingerprint. That is WS5's job, so it is expected at this stage.
- The cost was 1499 lines against an estimate of 500–1000. The overrun is in the bookkeeping, not the mathematics.

## Verdict

WS1 is complete and verified. Go-ahead for WS2.
