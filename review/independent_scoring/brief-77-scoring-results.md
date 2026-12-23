# Brief 77: independent scoring results

Scored 2026-12-23 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `efffaf1`.

## Verdict

**Full marks, with one process note.**
- Rosser's weights, the sandwich property and the reduction to G± are machine-checked with no premises.
- The blueprint for stages A–E is written, and the analytic heart (F and f on [1, ∞)) is resolved on paper.
- No obligation changed status.

**The process note.** WS0's stop rule ("if the TIFR file cannot be opened, stop and report") was not followed literally. Motohashi returned HTTP 404, and the builder proceeded from the open arXiv sources the brief already allowed. The report says it did so at Alby's direction. That is a decision for Alby, the sources are opened and cited by page, and nothing was taken from memory. Accepted.

## Checks

| Check | Result |
|---|---|
| History linear from `0edc392`, no rewrites | yes |
| T0 commit 1 (`3c6695d`): spec, Brief 76 scoring, the audit, paper v39; byte-identical; nothing else | yes (5 files) |
| T0 commit 2 (`e6f30f8`): §31.2 pointer only | yes (12 lines in the notes) |
| `lake build` | OK, 18649 jobs |
| `bash PsiQ2/check.sh` | exit 0, integrity checks passed, 4564 fingerprint entries (all 4519 from Brief 76 unchanged), 0 broken links |
| `RosserWeights.lean`: forbidden tokens / apostrophe names | none / none |
| Frozen Lean touched | none |
| Baseline | 14 lines added, 0 removed or changed |

## The weights against the source

`rosserAdm D k 1 S`: every q ∈ S with k + pos(S, q) even has (∏_{r∈S, r>q} r)·q³ < D, where `pos S q` = #{r ∈ S : q ≤ r}, the 1-based position in decreasing order. So:
- λ⁺ (k = 1) tests the odd positions;
- λ⁻ (k = 0) tests the even positions;
- each by p₁ ⋯ p_{m−1}·p_m³ < D.

This is Rosser's truncation at β = 2, matching Kumchev–Tolev (4.17)–(4.18). The weight is (−1)^{|S|} = μ(d) on admissible S.

**The support point.** λ⁻(p) = −1 for every prime, because no condition applies at r = 1. So `siftedSum_ge_rosser` and `rosserLower_support` correctly assume that every p ∈ P is below D. The builder flagged that Kumchev–Tolev (4.11), read literally, is wrong at d = p. That is correct, and it is harmless where the source applies the weights (z ≤ D). It belongs in `docs/corrections.md` as a source note if it is not there already.

The sandwich is proved for every n, with a general P of primes. `rosserRem_le_axiom3` puts R visibly inside the registered Axiom 3 sum. The sanity script finds no violations.

## The blueprint (§34.2, `docs/linear_sieve_plan.md`)

The sources are:
- [BJS] Bordignon–Johnston–Starichkova, arXiv 2207.09452, Theorem 6, as the target theorem;
- [KT] Kumchev–Tolev §4.2, and [L] Lichtman, Lemma 4.3, for the weights and the sandwich.

The reduction to the registration:
- remove the primes below w(C, ε) to reach the (1 + ε) form;
- set the level to y^u/Q;
- bound C₁(ε) ≤ 631;
- absorb the change from X to |A| into the S = ∅ term.

These are consistent with the reviewer's audit reductions.

Points for the reviewer to watch in later briefs:
1. **Steps cited to Nathanson ch. 9 (unopened)** are marked in §34.1. Each must be **proved** in Lean, not cited: the identity G± = V ± ΣT_n, the T_n induction, and the series expansions of F and f. A proof in Lean removes the citation problem, but each step's statement must be derived in the notes before it is built.
2. **The two "adjoint function" arguments** (f(2) = 0, and the constant 2e^γ via mathlib's `eulerMascheroniConstant_eq_neg_integral_log`) are the builder's own derivations. They are fine as proof routes, because Lean checks them. They are the highest-risk analytic step (Brief 80), and the brief for it should require the paper derivation to be written out and checked first.
3. **The claim that f_n vanishes for s > n + 2** makes each F(s) and f(s) a finite sum at fixed s. That would simplify the analysis a great deal, and it should be checked against the source when Brief 78 starts.
4. **C₁(ε) ≤ 631 beyond the printed table** rests on the definition and monotonicity in [BJS] Lemma 14. Brief 82 should either prove the monotonicity or stay within the printed range of ε.
5. **The fundamental lemma plays no part in this route.** That is fine; Brief 72's lemma stays for Theorem 35.

Proposed sequence: 78 (the f_n and their decay), 79 (F and f as series, f(2) = 0), 80 (2e^γ and matching the closed forms), 81 (main terms), 82 (assembly). Each is 1500–3000 lines.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Step 0 / T0 | done | done |
| WS0, source opened, theorem implies the registration | ~80% | done, with a substituted source (see process note) |
| WS1 blueprint, heart resolved | ~75% | done |
| WS2 weights plus sandwich | ~75% | done |
| WS2 reduction | ~80% | done |
| Records honest, no status change | ~95% | yes |

509 lines in `RosserWeights.lean`. None of the failure modes occurred. The forbidden placeholder the builder typed while drafting never reached a commit.

## Notes

1. **Paper.** v40 adds a paragraph after Theorem 39 describing Rosser's weights, the sandwich and the reduction (cited to [14, §4.2]), with the remaining main-term analysis stated plainly, plus the tag (brief-77) and the declarations.
