# Brief 80: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `9bea21f`.

## Verdict

**Full marks.** All five deliverables Alby required are machine-checked as separate headlines with no premises. Each convergence and boundary passage is its own named lemma, and the J1–J15 table is written out in §37.1. No obligation changed status.

## Checks

| Check | Result |
|---|---|
| History linear from `9b51c0b`, no rewrites | yes |
| T0 (`fabdb7c`): spec, Brief 79 scoring, paper v42; byte-identical; nothing else | yes (4 files) |
| `lake build` | OK, 18661 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4850 fingerprint entries (all 4742 from Brief 79 unchanged), 0 broken links |
| `LinearSieveConst.lean`: forbidden tokens / apostrophe names | none / none |
| Frozen Lean touched | none |
| Baseline | 88 lines added, 0 removed or changed |

## The five deliverables

1. **Convergence** (J1–J4, J6): `Ein_hasDerivAt`, `Ein_le`, `integrableOn_qInt`, `integrableOn_qDerivInt`, `qfun_hasDerivAt` (differentiation under the integral), `qfun_le` (q ≤ 1/s), `le_qfun` (1/(s + 1) ≤ q), `qfun_continuousOn`.
2. **Boundary terms**, each separate:
   - `boundary_zero` and `boundary_atTop` (the two ends of e^{−sx}·xφ);
   - `mul_deriv_qfun` (s·q′(s) = −q(s + 1));
   - `tendsto_mul_phiE_qfun_one` (q(1) = lim Xφ(X));
   - `boundary_log_zero` (the 0⁺ boundary of the J13 integration by parts);
   - `Ein_sub_log_eq`.
3. **The Euler link:** `tendsto_Ein_sub_log` (Ein(x) − log x → γ, via mathlib's `eulerMascheroniConstant_eq_neg_integral_log`), and `qfun_one_eq` (q(1) = e^{−γ}).
4. **The constant:** `Pfn_eq_div`, `mul_Pfn_eq_integral`, `Adj_const`, `tendsto_Adj`, `Adj_two_eq`, and **`Aconst_eq_two_exp_eulerMascheroni : Aconst = 2·exp γ`**. Baseline: premises=[], other=[], closure empty, standard axioms.
5. **The matching:** **`FF_eq_sieveF0`** on [1, 5] and **`ff_eq_sieveSmallF0`** on [2, 6], closed intervals with endpoints included, plus the four interval steps. Premises=[].

**Fidelity.** The three key statements mention only definitions that predate this brief (`Aconst`, `FF`, `ff`, `ChenMargin.sieveF0`, `ChenMargin.sieveSmallF0`) and mathlib's γ. So the clamped auxiliary integrands of `Ein`, `qfun` and the rest cannot affect what they assert.

**s = 3 in J7.** It is handled by proving `ff_continuous` on all of ℝ, from 𝕗 = 0 below 2 and 𝕗(2) = 0. Then s𝔽(s) = A + ∫₃^s 𝕗(t − 1) holds for every s ≥ 1: on [1, 3] the integral vanishes, because 𝕗(t − 1) = 0 for t − 1 < 2. So sP is an integral of a continuous function. That is a clean resolution, and the reviewer checked it.

**Sanity numbers (evidence):** q(1) = 0.5614594819 against e^{−γ} = 0.5614594836; ⟨P, q⟩ ≈ 2 at s = 2 to 8; A·q(1) = 1.9999988; s·q(s) → 1.

## The identification gap

Recorded in §37.3 and STATUS: the registered closed forms are now proved equal to the series sieve functions (times 2e^γ) on [1, 5] and [2, 6]. That closes, for these ranges, the gap noted in Brief 74. No status changed, which is correct, since the obligation itself is not yet proved.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~90% | done |
| D1 convergence | ~75% | done |
| D2 boundary terms | ~70% | done |
| D3 Euler link | ~70% | done |
| D4 A = 2e^γ | ~55% | done |
| D5 matching | ~65% | done |
| Audit grouped by deliverable | ~90% | done |

894 lines, below the estimate of 2000–3000. None of the failure modes occurred.

## Notes

1. **Paper.** v43 completes the sieve-function part of the Hypothesis (LS) paragraph: the adjoint q, the constant A = 2e^γ, the boundary steps proved separately, and the identification 𝔽 = 2e^γF₀ and 𝕗 = 2e^γf₀ on the registered ranges. It states what remains (the main terms and the assembly). The tag is brief-80, and the declarations are updated.
2. **Next.** Brief 81 (Stage D): the main-term identity G± = V ± ΣT_n, T₁, partial summation, and the T_n induction with ε ≤ 1/150 (corrected in Brief 78), giving G⁺ ≤ V(𝔽 + Cε) and G⁻ ≥ V(𝕗 − Cε). This is the combinatorial and partial-summation stage, and the largest remaining risk; several steps there are cited to Nathanson ch. 9 in the sources and must be derived in the notes first.
