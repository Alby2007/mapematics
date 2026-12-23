# Brief 81: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `5061df5`.

## Verdict

**Full marks.** Stage D (D1–D5) is machine-checked. The main-term theorems:
- `rosserG_upper_le`: G⁺ ≤ V(z)(𝔽(s) + 29600ε) for s ≥ 1;
- `rosserG_lower_ge`: G⁻ ≥ V(z)(𝕗(s) − 29600ε) for s ≥ 2.

Both have premises=[] in the obligation audit; their only hypotheses are the explicit mathematical ones stated in the theorems. No obligation changed status. No partial freeze was needed, against the reviewer's 50% prediction of one.

## Checks

| Check | Result |
|---|---|
| History linear from `9bea21f`, no rewrites | yes |
| T0 (`ab54554`): spec, Brief 80 scoring, paper v43; byte-identical; nothing else | yes (4 files) |
| `lake build` | OK, 18665 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4952 fingerprint entries (all 4850 from Brief 80 unchanged), 0 broken links |
| `LinearSieveMain.lean`: forbidden tokens / apostrophe names | none / none |
| Frozen Lean touched | none |
| Baseline | 42 lines added, 0 removed or changed |

## The statements against what Brief 82 needs

`rosserG_upper_le` and `rosserG_lower_ge` take these hypotheses:
- P primes, each below z;
- 0 ≤ δ < 1 on P;
- 0 ≤ ε ≤ 1/150;
- the dimension condition `Vb P δ u ≤ (1+ε)(log v/log u)·Vb P δ v` for all 1 < u ≤ v;
- 1 < D and 1 < z, with s = log D/log z at least 1 (upper bound) or at least 2 (lower bound).

`Vb P δ u` = ∏_{p∈P, p<u}(1 − δ(p)). With P below z, `Vb P δ z` = `sieveV δ P`, the V of the registration. `rosserG` is Brief 77's main term, so the chain is X·G⁻ − R ≤ S ≤ X·G⁺ + R, and then G± against V·(𝔽, 𝕗) ± 29600ε·V, with 𝔽 = 2e^γF₀ on [1, 5] and 𝕗 = 2e^γf₀ on [2, 6].

**Satisfiability of the dimension hypothesis** (checked by the reviewer, for Brief 82). The condition for all 1 < u ≤ v includes u below every prime of P, where Vb = 1, so it forces a lower bound on the full product. Once the primes below w are removed (E1), the registered Axiom 2 gives the following, whenever C/log w ≤ ε:
- for u ≥ w: V(u)/V(v) ≤ (1 + C/log u)·log v/log u ≤ (1 + ε)·log v/log u;
- for u < w: V(u) = 1, and V(v) ≥ log w/((1 + C/log w)·log v), which gives the bound.

So Brief 82 can meet the hypothesis by choosing w with C/log w ≤ ε. The open/closed boundaries of Axiom 2 are harmless, since it holds for every real y₁ ≥ 3/2.

## WS0 and the differences from the brief

- **Provenance.** D1 was derived following Lichtman (4.3)–(4.4) and [BJS] (28). D2 was derived here (Nathanson (9.13), unopened). D3 was derived here (the statement is Lemma 7 of arXiv 2007.08774, printed without proof). D4 was derived following [BJS] Lemma 11. D5 was derived here.
- **The D4 constants:** τ₁ = 3, τ_{n+2} = ρτ_{n+1} + 10κⁿ with ρ = 0.9913. The partial sums are at most 29592.3, so C = 29600 is explicit. That is consistent with the reviewer's estimate of order 10⁴.
- **Exact sanity checks** of D1 and D2 pass in all 12 rational cases; D3's numerical cases pass.
- **The recursion removes the largest prime** (the brief said smallest), because the smallest prime carries the failing condition. That is correct, and it is checked by the exact script.
- **D3 needs Φ(w) ≥ 0,** which the printed Lemma 7 omits; with Φ ≡ −1 the inequality fails. That is a genuine source omission, and it is harmless in use, since Φ ≥ 0 in D4. It should be logged in `docs/corrections.md` as a source note if it is not there already.
- **The dimension condition for all u ≤ v:** satisfiable, as above.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 plus exact checks | ~85% | done |
| D1, D2 | ~75% | done |
| D3 | ~55% | done |
| D4 | ~40% | done |
| D5 | ~40% | done |
| Partial freeze | ~50% | none needed |
| Premises all [] | ~95% | yes |

1542 lines, below the estimate of 2000–3000. None of the failure modes occurred.

## Notes

1. **Paper.** v44 adds the main-term analysis to the Hypothesis (LS) paragraph: the identity, the recursion, partial summation, the induction, and the final bounds with their exact hypotheses and C = 29600. It notes the derived Nathanson steps and the omitted hypothesis Φ(w) ≥ 0, and says what remains (the assembly). The tag is brief-81, and the declarations are updated.
2. **Next.** Brief 82 assembles `linearSieve_proved : linearSieve_obligation`:
   - E1, removing the small primes;
   - E2, the (1 + ε) condition from Axiom 2, as checked above;
   - E3, the level, the endpoints u = 1 and u = 2, and the remainder;
   - E4.

   After it, Chen's argument for 2p + 1 would rest on `siegelWalfisz_obligation` alone.
