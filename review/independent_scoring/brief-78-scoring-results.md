# Brief 78: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `4722e9c`.

## Verdict

**Full marks.** Stage B is machine-checked with no premises: h and H, B4, B5 with κ = 9607/10000 (not loosened) and κ̃ = 9214/10000, the support, the recursion, the decay B6, and summability. WS0 confirmed and corrected the reviewer's Stage-D finding, found two misprints in [BJS], and ran the key sanity check. That check found the series 1 + Σ_odd f_n and 1 − Σ_even f_n equal to the registered closed forms to within 2.1·10⁻⁶, which de-risks Briefs 79–80.

## Checks

| Check | Result |
|---|---|
| History linear from `efffaf1`, no rewrites | yes |
| T0 (`9f3b28c`): spec, Brief 77 scoring, paper v40; byte-identical; nothing else | yes (4 files) |
| T0 records (`c7dc76d`): `docs/corrections.md` only | yes |
| `lake build` | OK, 18653 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4658 fingerprint entries (all 4564 from Brief 77 unchanged), 0 broken links |
| `LinearSieveFn.lean`: forbidden tokens / apostrophe names | none / none |
| Frozen Lean touched | none |
| Baseline | 16 lines added, 0 removed or changed |

## Definitions against [BJS]

- `hfn s = e^{−max(s,2)}·3/max(s,3)`. This is e^{−2} on [1, 2], e^{−s} on [2, 3] and 3e^{−s}/s on [3, ∞), matching (7) on s ≥ 1. On (0, 1) it gives e^{−2}, where [BJS] has e^{−2}/s; that range is never used.
- `fn 1 s = max(3 − s, 0)/s`, and `fn (n+2) s` = s⁻¹·∫_{max(s, cLow(n+2))}^{n+4} fn (n+1) (t − 1). This matches (15)–(17), with upper limit (n + 2) + 2. On (0, 1), f₁ exceeds 2; again unused.
- `fn_recursion` restates it with ∫ over (max(s, c), ∞), using the support, as the brief asked.
- `Hfn s` = ∫_{(s−1,∞)} h(u) du, the same as ∫_s^∞ h(t − 1) dt.

## The numerics

The slack in B5 at s = 2 is 4.57·10⁻⁶, matching the reviewer's figure. The proof:
- encloses e^{−1} in [0.36787944, 0.36787945] from mathlib's bounds on e;
- bounds E₁(3) by degree-8 Taylor polynomials of 1/u on [3, 11], with the moments computed exactly, plus a tail beyond 11;
- closes the final step as a polynomial inequality in e^{−1}, with a margin of 4.1·10⁻⁶.

Everything is closed by norm_num, linarith or nlinarith; there is no `native_decide`.

## The blueprint corrections (WS0)

- **The Stage-D ratio.** 0.9607 + 4.585ε is 1.00655 at ε = 1/100 and is below 1 only for ε < 1/116.67. The plan now uses ε ≤ 1/150 (ratio 0.99127), with a correction note. Brief 82 must remove enough small primes to reach that ε, which is always possible.
- **A second slip.** 2e²/(1 − κ) is 376, not "below 51".
- **[BJS] misprints, logged in corrections:**
  - Lemma 9's constants for s₀ ≤ 2.8 fail on (s₀, s₀ + 0.2]. The 4e/3 part used here is correct.
  - Lemma 12's "ε ≤ 1/74" fails with the printed constant. It holds for ε ≤ 1/78.6, or at 1/74 with Lemma 9 corrected.

  Neither affects the project.
- **Proofs written out in the notes:** [BJS] states the support and monotonicity without proof, and cites Lemma 8 to Nathanson. The builder wrote out all three; all are proved in Lean in any case.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 (definitions, ratio, sanity) | ~85% | done |
| WS1 h, H, B4 | ~85% | done |
| WS1 B5 | ~60% | done (κ unchanged) |
| WS2 definition, support, properties | ~70% | done |
| WS2 decay B6 | ~60% | done |
| Records honest, plan corrected | ~90% | yes |

780 lines, below the estimate of 1500–2500. None of the failure modes occurred. The README's "latest frozen brief" line still says Brief 77; the next brief's records should refresh it.

## Notes

1. **Paper.** v41 extends the Hypothesis (LS) paragraph with the f_n, their support and decay, the B5 margin and the numerical agreement (evidence only), and adds reference [15] (Bordignon–Johnston–Starichkova, arXiv 2207.09452v6). The tag is now brief-78, and the declarations are updated.
