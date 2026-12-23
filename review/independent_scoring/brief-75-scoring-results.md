# Brief 75: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `135caeb`.

## Verdict

**Full marks.** Chen's argument for 2p + 1 is machine-checked end to end. The endpoint `exists_prime_almostPrime_two_mul_add_one_of_linearSieve` has premises exactly [linearSieve_obligation, siegelWalfisz_obligation, switchedDistribution_obligation], with nothing unjustified in its closure, and uses only the standard axioms. `IsAlmostPrime 2 n` is `n ≠ 0 ∧ n.primeFactorsList.length ≤ 2`, that is Ω(n) ≤ 2.

There is one deviation from the spec: explicit densities in place of the limits. It is mathematically sound, disclosed, and absorbed by a new premise-free margin theorem.

## Checks

| Check | Result |
|---|---|
| History linear from `d5056c5`, no rewrites | yes |
| T0: spec, Brief 74 scoring and paper v36 byte-identical; nothing else in T0 | yes (4 files) |
| `lake build` | OK, 18639 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4425 fingerprint entries (all 4247 from Brief 74 unchanged), 0 broken links |
| Forbidden tokens / apostrophe names in the four new files | none / none |
| Frozen Lean touched | none: only new files, audit, fingerprint, `check.sh`, `AxiomAudit`, `ARCHITECTURE.md` |
| Baseline diff | additions only; `HYP switchedDistribution_obligation \| status=open` |

## Headlines (baseline)

| Declaration | Premises |
|---|---|
| `exists_prime_almostPrime_two_mul_add_one_of_linearSieve` | linearSieve, siegelWalfisz, switchedDistribution |
| `dyadic_positive` | the same three |
| `switched_upper_normalised` | the same three |
| `switchedMass_le` | siegelWalfisz |
| `chenMarginD_ge` | none |

## The new obligation

`switchedRemSum j x` = Σ over squarefree r ≤ ⌊x^{0.499}⌋ of |switchedClass − switchedWCoprime/φ(2r)|.
- The class is m ≡ 1 (mod 2r) over m ∈ [2x + 3, 4x + 3), weighted by `switchedA` = #`chenTriplesSmall`/`chenTriplesLarge` (zN, yN, 4x + 3). These are the library's own triple sets.
- The obligation asks that the sum be at most x/(log x)^A eventually, for every A > 0.

**Main term.** For odd r, φ(2r) = φ(r). For r = 2r′, the residues mod 4r′ coprime to 2r′ are the odd residues coprime to r′, and there are φ(4r′) of them. Equidistribution mod 4 comes from p₃. So 1/φ(2r) is the right density.

**Truth.** It is a BV statement for α ∗ β with α on p₁p₂ ∈ [x^{1/5}, x^{2/3}] and β on primes, so it is true by the classical convolution BV. Brief 76 is to derive it from SW. The sanity script supports the main term, and its discrepancies shrink from 10⁶ to 10⁷.

## The density deviation

WS2 proves explicit bounds W_j ≤ (D_j + η)·2x/log x, with D₀ = 23/40 and D₁ = 7/5000, rather than the limits δ₁ ≈ 0.4988 and δ₂ ≈ 2·10⁻⁵. Both are valid upper bounds.

`chenMarginD_ge` proves 2f₀(4.99) − ∫F₀ − (6/5)F₀(2.994)(½D₀ + D₁) ≥ 1/100, with no premises. The reviewer's float of the left side is 0.01740: 0.560446 − 0.427258 − 0.400802·0.2889. Recomputed from Brief 73's rigorous enclosures it is about 0.0102, so the proof's slack is thin but sufficient, and it is kernel-checked. The η budget used is 1/200, below 1/100.

The spec suggested `chenMargin_ge` as the endpoint of positivity. The substitution is disclosed (§32.4), changes no threshold or ε, and is conservative. Acceptable.

The builder also corrected the spec's claim that W_j ≥ x^{1/2} suffices: c·x/log x is needed, and `switchedW_ge` proves it.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 (item 3 closes) | ~85% | done |
| WS1 plus sanity | ~85% | done |
| WS2 density | ~55% | done (explicit D_j) |
| WS3 | ~65% | done |
| WS4 | ~55% | done |
| WS5 endpoint | ~45% | done |
| Records honest | ~95% | yes |

2899 lines, against an estimate of 3000–4500. None of the failure modes occurred.

## Notes

1. **Paper.** v37 adds Hypothesis (SD) and Theorem 38 (the P₂ endpoint, conditional on (LS), (SW), (SD)), and updates the abstract, introduction, tag and declarations. The paper still contains six nested sub/sup constructions in sections written before Brief 72 (lines 69, 89, 101, 330 twice, 422). They render correctly. They are legacy, and a clean-up pass could reword them per AGENTS.md.
2. **Next.** Brief 76 derives `switchedDistribution_obligation` from `siegelWalfisz_obligation`, using the ch. 26 pipeline: character expansion, the primitive reduction, Siegel–Walfisz for the small conductors via p₃ at scale ≥ x^{1/3}, and Theorem 24 for the large conductors with M = p₁p₂ and N = p₃, both in [x^{1/10}, x^{9/10}]. The endpoint would then rest on (LS) and (SW) only.
