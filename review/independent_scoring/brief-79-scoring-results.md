# Brief 79: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `9b51c0b`.

## Verdict

**Full marks.** C1–C4 are machine-checked with no premises: 𝔽 and 𝕗 as series, their continuity and bounds, the integral system, the decay limits, and `ff_two_eq_zero : ff 2 = 0`. No obligation changed status. The README now names Brief 79, and INDEX gained the missing Brief 78 entry.

## Checks

| Check | Result |
|---|---|
| History linear from `4722e9c`, no rewrites | yes |
| T0 (`b5ad558`): spec, Brief 78 scoring, paper v41; byte-identical; nothing else | yes (4 files) |
| `lake build` | OK, 18657 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4742 fingerprint entries (all 4658 from Brief 78 unchanged), 0 broken links |
| `LinearSieveFF.lean`: forbidden tokens / apostrophe names | none / none |
| Frozen Lean touched | none |
| Baseline | 28 lines added, 0 removed or changed |

## Statements

- `FF s = 1 + ∑' n, fn (2n+1) s`; `ff s = if 2 ≤ s then 1 − ∑' n, fn (2n+2) s else 0`; `Aconst = 3·FF 3`, with `Aconst_eq` giving 3 + 3Σ f_{2n+3}(3).
- `mul_FF_eq_Aconst`: s𝔽(s) = A on [1, 3]. `mul_FF_eq_integral`: s𝔽(s) = A + ∫₃^s 𝕗(t − 1) for s ≥ 3. `mul_ff_eq_integral`: s𝕗(s) = 2𝕗(2) + ∫₂^s 𝔽(t − 1) for s ≥ 2.
- `ff_two_eq_zero`, `mul_ff_eq_integral_of_two`, and `ff_continuousOn_Ioi`.
- C3: |𝔽 − 1| and |𝕗 − 1| ≤ 3c·e^{−s}/s for s ≥ 3, with c = 2e²/(1 − κ). Hence s²(𝔽 − 1), s²(𝕗 − 1) and s²(𝔽 − 𝕗) → 0.

## C4 checked by hand

The builder used P(s) = s(𝔽 − 𝕗) and Λ = (s − 1)P(s) − ∫_{s−1}^s P, a variant of the blueprint's form, constant on [3, ∞).
- On [2, 3]: s𝔽 = A, and s𝕗 = 2𝕗(2) + ∫₂^s A/(t − 1) = 2𝕗(2) + A·log(s − 1). So P = A − 2𝕗(2) − A·log(s − 1).
- Λ(3) = 2P(3) − ∫₂³ P = 2(A − 2B − A log 2) − (A − 2B − A(2 log 2 − 1)) = −2B, where B = 𝕗(2).

With Λ → 0 this gives B = 0. Correct.

## Sanity numbers (evidence)

A = 3.5621428 against 2e^γ = 3.5621448, a difference of 2.07·10⁻⁶, consistent with the truncation in Brief 78. 𝕗(2) = 1.3·10⁻⁶. The C2 residuals are at most 1.04·10⁻⁶, and s²(𝔽 − 𝕗) decays as expected.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 sanity | ~95% | done |
| WS1 | ~85% | done |
| WS2 s𝔽 = A | ~90% | done |
| WS2 termwise identities | ~60% | done (uniform 2κⁿ bound) |
| WS3 C3 | ~80% | done |
| WS3 C4 | ~55% | done |
| README refreshed | ~90% | done |

631 lines, below the estimate of 1500–2500. None of the failure modes occurred.

The recorded differences from the brief (§36.3) are all fine: a uniform term bound 2κⁿ; C3 via h = 3e^{−s}/s rather than a sharper κ^s rate; and A = 2e^γ not claimed.

## Notes

1. **Paper.** v42 extends the Hypothesis (LS) paragraph: 𝔽 and 𝕗, their integral system, 𝕗(2) = 0 with its one-line argument, the decay, and what remains (A = 2e^γ), with the numerical value marked as a truncated evaluation. The tag is brief-79, and the declarations are updated.
