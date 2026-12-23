# Brief 74: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `d5056c5`.

## Verdict

**Full marks.**
- The linear sieve is registered as `linearSieve_obligation`. The reviewer read the definition in full and judges it faithful under the recorded reading, and true.
- `chenMain_lower`, `chenSmall_upper` and `chenMainSmall_combined` have premises exactly [linearSieve_obligation, siegelWalfisz_obligation], with nothing unjustified in their closures. `two_chenMargin_eq` and the non-vacuity witness have none.
- WS0 settled both questions the brief set for Brief 75. (d) confirms the reviewer's paper finding: the registered switched obligation, which covers odd moduli only, cannot give the T-terms with the printed constant.

## Checks

| Check | Result |
|---|---|
| History linear from `5c1af89` (Brief 73), no rewrites | yes |
| `brief-73` pushed (Step 0) | yes, at `5c1af89` per the report; `ls-remote` lists it |
| T0 files byte-identical: spec, Brief 73 scoring, paper v35 | all identical |
| `lake build` | OK, 18629 jobs |
| `bash PsiQ2/check.sh` | exit 0, "PsiQ2 integrity checks passed", 4247 fingerprint entries (all 4129 from Brief 73 unchanged), 0 broken links |
| Forbidden tokens / apostrophe names in the four new files | none / none |
| Obligation baseline diff | additions only; `HYP linearSieve_obligation \| status=open` |
| Headline premises (baseline) | `chenMain_lower`, `chenSmall_upper`, `chenMainSmall_combined`: [linearSieve, siegelWalfisz]; `two_chenMargin_eq`, `linearSieveHyp_nonvacuous`: none; standard axioms |

## Fidelity review of `linearSieve_obligation`

The hypotheses are:
- nonnegative weights on [1, N];
- P a set of primes at most y;
- 0 ≤ δ < 1;
- Axiom 2 at κ = 1 for all 3/2 ≤ y₁ ≤ y₂ over P ∩ (y₁, y₂], with one constant C;
- y, X → ∞, and eventually y^u ≤ X;
- Axiom 3 for every A > 0, over squarefree d = ∏S ≤ y^u, with r_d defined exactly by Axiom 1.

The conclusion is in family form: for every η > 0, eventually the lower bound with 2e^γ f₀(u) on u ∈ [2, 6] and the upper bound with 2e^γ F₀(u) on u ∈ [1, 5].

- **Implied by the print:** yes, under the recorded reading. X is restored, as the printed quotient omits it (a misprint, logged in corrections). The added hypotheses (every A, D ≤ X), the bounded ranges and the family-wise o(1) all weaken it. The upper range u ≥ 1 is within the print (no range given) and the beta sieve at β = 2.
- **True:** yes, by Iwaniec's theorem under the one-sided dimension condition. One point the reviewer checked: u is measured against the bound y, not max P. If P's primes are smaller, the true s is larger; f is increasing and F decreasing, so the stated bounds still follow.
- **Not vacuous:** the witness (the integers of [1, x] sifted by the odd primes up to log x, at u = 2) satisfies every hypothesis.
- **Identification of F and f:** existence comes from Brief 73's WS3; uniqueness is not formalised (a recorded gap). The registration names the closed forms, so nothing downstream depends on it.

The instance definitions are as specified: `S1` counts p ∈ `primesIn x` with 2p + 1 free of odd primes below x^{1/10}, `S2` sums over q ∈ [x^{1/10}, x^{997/3000}), and ε = 1/1000 throughout.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Step 0 / T0 | done | done (see note 1) |
| WS0 (a)–(d) | done; (d) a gap | done; (d) a gap, two sufficient forms recorded |
| WS1 faithful, plus non-vacuity | ~75% | done |
| WS1 uniqueness | ~45% | not closed (recorded) |
| WS2 | ~85% | done (`MertensPowerRange.lean`) |
| WS3 | ~70% | done |
| WS4 | ~50% | done (merged weighted sequence per piece, as recommended) |
| Combined headline | ~45% | done |
| Records honest | ~95% | yes |

1978 lines, against an estimate of 2500–4000.

## Notes

1. **T0 scope.** The T0 commit also carried two STATUS paper-map rows (Theorems 34 and 35), left over from an earlier uncommitted edit. They are accurate, but the map still says tag brief-72 and lacks Theorems 36 and 37; Brief 75's records pass should refresh it.
2. **Foreign commit `91e7493`.** A documentation-hygiene commit from a separate Devin session, between WS1 and WS2. It commits the ARCHITECTURE.md rewrite that Briefs 73 and 74 left untouched, and settles that question. It touches docs only; the gate passes with it.
3. **The prime-2 gap.** Brief 75 must choose between two forms, either of which suffices:
   - the switched remainder for all squarefree r, with main term 1/φ(2r);
   - the switched remainder for even n only, which is distribution of B_j in classes mod 4r.

   Either would be a new or amended obligation, or better, proved from Siegel–Walfisz as in plan Brief 76. The registered `almostPrimeDistribution_obligation` stays faithful and frozen.
4. **Paper.** v36 adds Hypothesis (LS) and Theorem 37 (2S₁ − S₂ against the constants of Theorem 36), records the prime-2 gap honestly, and updates the abstract, introduction, tag and declaration list.
