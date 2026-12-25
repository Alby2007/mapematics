# Brief 105: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `c86903b`.

## Verdict

**Full marks.** The combinatorial heart of Iwaniec 1980 is in Lean and unconditional:
- **the grid and boxed Rosser weights,** with their sieve inequalities (`siftedSum_le_box` and `siftedSum_ge_box`);
- **Lemma 1** (`splitPair_spec`);
- **Iwaniec's count bound** exp(8ε⁻³) (`card_sigSet_lt_exp`);
- **the headline** `boxedRemainder_eq_sum_bilinear` (and its lower twin), with coefficients that satisfy `WellFactorableHyp`'s `IwaniecCoeff` **exactly**. No corrected class was needed, and `WellFactorableHyp.lean` is untouched.

**Size:** 1,671 lines, inside the estimate. Every "our completion" step is listed. The builder's disclosed self-corrections of its notes before committing are good practice.

## Checks

| Check | Result |
|---|---|
| History linear from `add00d5`, no merges, 6 commits | yes |
| T0 (`2adbb2b`): spec and Brief 104 scoring, byte-identical; no paper | yes (2 files) |
| Paper changed | no |
| Lean files | additions only (`IwaniecWeights.lean` 649 lines, `IwaniecSplit.lean` 1,022 lines, the audit file) plus the registries |
| Obligation baseline | additions only (0 removed) |
| PDFs in git | none |
| `lake build` | OK, 18797 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 105, 36 entries, 0 disagreements; 41 endpoints; gen_fidelity up to date |
| **`#print axioms`** (mine): `boxedRemainder_eq_sum_bilinear`, `boxedRemainderLower_eq_sum_bilinear`, `siftedSum_le_box`, `siftedSum_ge_box`, `card_sigSet_lt_exp` | all `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## Statements, read

- **The sieve inequalities** (source): for a ≥ 0 on [1, N], S(a, P) ≤ X·Σ_S λ⁺_box(S)∏δ(p) + Σ_S λ⁺_box(S)·r_S, and the reverse with λ⁻_box. These are genuine sieve inequalities: the main term and the signed remainder are kept separate.
- **`card_sigSet_lt_exp`:** for 1 < D and 0 < ε ≤ 1, #sigSet D ε P < exp(8/ε³), for every P. This is Iwaniec's bound.
- **`splitPair_spec`:** under 1 ≤ M, 1 ≤ N and D ≤ MN, every signature with the c₂ condition splits as σ = σ₁ + σ₂, with grid products ≤ M and ≤ N. **It omits the printed claim that the parts are themselves admissible.** The builder disclosed this, and nothing downstream uses it.
- **`boxedRemainder_eq_sum_bilinear`:**
  - the boxed upper remainder over P.powerset equals Σ over sigSet of `bilinearRemainder x (lenM) (lenN) a b`;
  - every coefficient satisfies `IwaniecCoeff z` at the stated lengths;
  - #sigSet ≤ (⌊ε⁻¹¹⌋ + 2)^⌊ε⁻²⌋.

  **The lengths:** lenM = ⌊D^ε·M^{1+η}⌋ + 1 and lenN = ⌊N^{1+η}⌋ + 1, which is Iwaniec's p. 312 shape. The hypotheses are hP (odd primes below z) and z² ≤ D.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Level recorded | ~95% | yes |
| Grid covering and disjointness | ~90% | yes |
| Count bound, exp(8ε⁻³) or explicit | ~70% | yes, both: the explicit form and exp(8ε⁻³) |
| Boxed sandwich, reusing `RosserWeights` | ~60% | yes, with the reused lemmas listed |
| Lemma 1 | ~80% | yes (without the parts' admissibility, unused) |
| Headline with `IwaniecCoeff` | ~55% | yes, exact |
| Coefficient-class mismatch | ~35% | none |
| WS3 done | ~25% | no |
| Stall or scope guard | ~35% | no |
| Lines 1,200–3,000 | | 1,671 |

## For Brief 106

1. **The main terms** of the boxed weights (Iwaniec §5, Theorem 4, Lemma 4, (19)). Note the builder's boxed weights relax the even step by the factor 1 + η. The comparison with the unboxed Rosser main terms (`rosserG_upper_le` and `rosserG_lower_ge`) must absorb that relaxation as well as the boundary classes A–D.
2. **The length bookkeeping** against H. H fixes M = ⌈x^μ⌉ and N = ⌈x^{θ−ε−μ}⌉ for an exponent μ that H chooses. So the sieve must choose its M and N so that lenM ≤ ⌈x^μ⌉ and lenN ≤ ⌈x^{θ−ε−μ}⌉. Coefficients supported on shorter ranges still satisfy `IwaniecCoeff` for the longer ones. This forces D^{(1+ε)(1+η)} ≲ x^{θ−ε}, as the builder noted, and z ≤ x^{(θ−ε)/2} from z² ≤ D.

## Paper

No change.
