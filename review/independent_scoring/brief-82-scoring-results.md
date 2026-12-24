# Brief 82: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `9f66fb9`.

## Verdict

**Full marks.** `linearSieve_proved : linearSieve_obligation` is machine-checked with no premises, and the registered obligation is proved as originally written. `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` assumes exactly [siegelWalfisz_obligation]. The linear-sieve programme (Briefs 77–82) is complete.

## Checks

| Check | Result |
|---|---|
| History linear from `5061df5`, no rewrites | yes |
| `LinearSieve.lean` (the obligation's definition) untouched since the Brief 74 freeze `d5056c5` | yes: no commits to it in `d5056c5..9f66fb9` |
| T0 (`64f92c5`): spec, Brief 81 scoring, paper v44; byte-identical; nothing else | yes (4 files) |
| T0 records (`5296e33`): `docs/corrections.md` only | yes |
| `lake build` | OK, 18669 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 5032 fingerprint entries (all 4952 from Brief 81 unchanged), 0 broken links |
| `LinearSieveProof.lean`: forbidden tokens / apostrophe names | none / none |
| Frozen Lean touched | none |
| Existing baseline lines changed | exactly one: `linearSieve_obligation` from open to proved |

## The headlines (baseline)

- `HEADLINE PsiQ2.linearSieve_proved | premises=[] | other=[] | axioms=[Classical.choice, Quot.sound, propext]`; closure assumed=[], unjustified=[].
- `HYP_CONCLUDED_BY PsiQ2.linearSieve_obligation | PsiQ2.linearSieve_proved | premises=[] | other=[]`.
- `HEADLINE PsiQ2.exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz | premises=[PsiQ2.siegelWalfisz_obligation] | other=[]`. Its closure: assumed=[siegelWalfisz_obligation]; proved=[pntLogPowerError, primeInputForThm13_2, theorem13_2_obligation, corollary13_4_obligation, linearSieve_obligation, smallConductorInput_obligation, switchedDistribution_obligation]; unjustified=[].

**What the endpoint means.** There are infinitely many primes p with Ω(2p + 1) ≤ 2, conditional on the Siegel–Walfisz theorem alone, which is not proved here and is ineffective.

## The proof against the reviewer's outline

- **Choices:** K₀ = 10⁵ (the largest coefficient is 30204ε, at u = 1); ε = min(1/150, η/K₀); w = exp(1 + 6C/ε); M = 4^⌊w⌋. The thresholds are all eventual in x.
- **Two recorded deviations, both sound:**
  - **z = 2y instead of y + ½:** any z > y with s′ → u works.
  - **y₁ = u^θ with θ = 1/(1 + ε/3), instead of y₁ ∈ (u − 1, u):** this handles the (y₁, y₂] versus [u, v) boundary with a multiplicative slack (log u/log y₁ = 1 + ε/3) rather than the integer argument. Valid, provided no prime of P′ lies in (u^θ, u) other than those counted. In fact the product over (u^θ, v] contains the product over [u, v), and every factor is at least 1, so including extra primes only helps. Correct.
- **The cases:** separate lemmas for 1 < u ≤ 5, u = 1 (using 𝔽(1) = A ≤ 4), 2 < u ≤ 6 and u = 2.
- **E1:** inclusion–exclusion (`sieveRemainder_smallSeq`), and the remainder comparison (`rosserRem_smallSeq_le`).
- **E2:** `hdim_of_axiom2` delivers exactly the hypothesis Brief 81 needs, as the reviewer checked at the Brief 81 scoring.

The paper reductions 3–5 of the hypothesis-fidelity audit are now formal.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~90% | done |
| E1 | ~80% | done |
| E2 | ~70% | done |
| The four cases | ~60% | done |
| `linearSieve_proved` plus corollary | ~60% | done |
| One status change only | ~90% | yes |
| Records honest | ~95% | yes |

1033 lines, below the estimate of 1500–2500. None of the failure modes occurred. The frozen endpoints of Briefs 74–76 still list `linearSieve_obligation` as a premise, as they should, since they are frozen. The new corollary supersedes them.

## The linear-sieve programme in summary (Briefs 77–82)

| Brief | Lines | Content |
|---|---|---|
| 77 | 509 | Rosser's weights, the sandwich, the reduction to G± |
| 78 | 780 | the f_n, support, decay (κ = 0.9607 with 4.6·10⁻⁶ slack) |
| 79 | 631 | 𝔽 and 𝕗, the integral system, 𝕗(2) = 0 |
| 80 | 894 | A = 2e^γ; the identification with the registered closed forms |
| 81 | 1542 | the main terms, C = 29600 |
| 82 | 1033 | the assembly, `linearSieve_proved` |

About 5400 lines in total, no stalls, and every brief at full marks.

## Notes

1. **Paper.** v45 adds **Theorem 40** (Hypothesis (LS) holds; hence P₂ for 2p + 1 under (SW) alone), with a proof sketch of the assembly. The abstract, the introduction and the post-Theorem 39 paragraph now say the argument rests on Siegel–Walfisz alone. The Hypothesis (LS) paragraph now describes a completed proof. The tag is brief-82, and the declarations are updated.
2. **What remains on this route:** only `siegelWalfisz_obligation`. Proving it needs zero-free regions for Dirichlet L-functions and Siegel's theorem, and the result is ineffective.
