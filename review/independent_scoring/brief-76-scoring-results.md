# Brief 76: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `0edc392`.

## Verdict

**Full marks.**
- `switchedDistribution_of_siegelWalfisz` proves Brief 75's frozen obligation exactly as registered, from [siegelWalfisz_obligation].
- `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz` has premises exactly [linearSieve_obligation, siegelWalfisz_obligation], with nothing unjustified in its closure, and uses only the standard axioms.
- The general convolution BV inequality (`sum_norm_apDiscrepancy_windowConv_le`) has no premises and was kept general, which is the cleaner option.

Chen's argument for 2p + 1 is now machine-checked conditional on the linear sieve and Siegel–Walfisz alone.

## Checks

| Check | Result |
|---|---|
| History linear from `135caeb`, no rewrites | yes |
| T0 (`1f1ceed`): spec, Brief 75 scoring, paper v37; byte-identical; nothing else | yes (4 files) |
| `lake build` | OK, 18645 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4519 fingerprint entries (all 4425 from Brief 75 unchanged), 0 broken links |
| Forbidden tokens / apostrophe names in `ConvolutionBV.lean`, `SwitchedBV.lean` | none / none |
| Frozen Lean touched | none: only the two new files, audit, fingerprint, `check.sh`, `AxiomAudit`, `ARCHITECTURE.md` |
| Existing baseline lines changed | exactly one: `switchedDistribution_obligation` from open to reduced, plus a new `HYP_CONCLUDED_BY` line with premises [siegelWalfisz_obligation] |

"Reduced" matches the registry's convention for obligations derived from SW (`smallConductorInput`, `corollary13_4`, `theorem13_2`, `pntLogPowerError`, `typeI`, `typeII`, `wellFactorableBV`), so the status change is correct.

## Against WS0 and the reviewer's paper estimates

- **Supports.** α ⊆ [x^{2/5}, 7x^{2/3}] is consistent with the reviewer's x^{0.43} to x^{0.67}; 7x^{2/3} is a looser constant and harmless.
- **Small conductors.** L = (log x)^{⌈A⌉+5}, with SW at exponent ⌈A⌉ + 6. The inner prime sums start at z − 1 ≥ x^{1/25}; this is a more conservative lower endpoint than the reviewer's x^{0.33}, and SW still beats every power of log. Orthogonality is used with the factor d rather than φ(d), which is weaker and so valid.
- **The general theorem's shape:** L·(κY(1 + log K₁) + νK₁) + 5400 log³Y·(2Y/L + 2√(K₁Y) + 2Y/√K₀) + 7200 log²Y·Q√Y, times e(1 + log Q). This matches the per-shell analysis x/D + √x(√K + √(x/K)) + D√x. Every power-saving term is at most x^{999/1000}, as reported.

The deviations from §33.1 recorded in §33.3 (7x^{2/3}, z − 1, ⌈A⌉, d for φ(d)) are all conservative. None weakens the obligation.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~90% | done |
| WS1 convolution BV | ~60% | done, general |
| WS2 small conductors from SW | ~75% | done |
| WS3 discharge plus corollary | ~55% | done |
| Registry status correct, no other drift | ~85% | yes |
| Records honest | ~95% | yes |

2347 lines plus the audit, against an estimate of 2000–3500. None of the failure modes occurred.

## Notes

1. **Paper.** v38 adds Theorem 39 ((SW) ⇒ (SD), hence P₂ for 2p + 1 under (LS) and (SW)), with a proof sketch, and updates the abstract, introduction, Hypothesis (SD)'s remark, Theorem 38's remark, the tag and the declarations. The six legacy nested sub/sup constructions remain (pre-Brief 72 sections).
2. **What remains on this route:** the linear sieve, and Siegel–Walfisz. The linear sieve is elementary but long; Siegel–Walfisz needs zero-free regions and Siegel's theorem.
