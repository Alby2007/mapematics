# Brief 62: independent scoring results

Scored 2026-12-22 against `holdout/brief-62-expectations.md`, from a fresh fetch at `master` = `2ca5eba`. The tag `brief-61` was pushed and is at `cfd0eca`. The tag `brief-62` exists only on Devin's machine, at `2ca5eba`, and was not pushed, as instructed.

## Checks

- History is linear from `cfd0eca`. The deletions are one line each in the README and INDEX, and the paper lines from the reviewer's own Brief 61 update.
- The reviewer files (the spec, the Brief 61 scoring file, and the paper `.md` and `.docx`) were committed byte-for-byte unchanged.
- `KFrameInterface.lean` and every frozen document are untouched. The erratum is in `docs/corrections.md`, as `AGENTS.md` requires.
- The added Lean lines contain no forbidden tokens.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18578 jobs). `check.sh` exits 0, with 3028 fingerprint entries and all earlier baselines unchanged.
- **Corrected obligation.** The reviewer printed both Props and diffed them. They differ in exactly one line: `√(↑M * ↑Q) + √(↑N * ↑Q)` became `↑Q * √↑M + ↑Q * √↑N`. Failure mode 2 is avoided.
- `typeIICharacterSum_obligation_implies_corrected : typeIICharacterSum_obligation → typeIICharacterSumCorrected_obligation`.
- `typeIICharacterSumCorrected_holds : typeIICharacterSumCorrected_obligation`.
- `#print axioms` gives the standard three for both.

## WS2 audit

All four sites were re-derived, not copied. The §15.5.1 conductor argument (§18.3) reads the per-m modulus range Q/m off the original weights, then recomputes. The corrected middle pieces carry the convergent sum Σ 1/(mφ(m)); only the √(MN) piece picks up log Q. Verdict: survives.

The supply side (§18.4) was answered from book pp. 284–286. Corollary 26.7 prints the per-block middle term as 2^{j/2}Q, which is what Q√M gives at M = 2^j. That is independent internal confirmation of the true bracket. Verdict: intact.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 | done | Done; `brief-61` tag pushed |
| WS1 items 1–3 | done | Done |
| WS1 stretch (a Lean proof that the frozen form is false) | ~30% | Stopped on budget before any library code. The 500–900 line estimate is recorded honestly; the frozen form stays "not discharged, very probably false (numerical)" |
| WS2: all sites survive | ~90% | Done: 3 unchanged, 1 "changed cost" (§16.1, where the supply side now has an explicit constant) |
| WS2: supply side from the pages | ~85% | Done, with page references and an internal textual check |
| WS3 / WS4 | done | Done; `ChenDominance` module-map gap repaired |

## Failure modes

None triggered. Devin pushed `master` at the end without being asked, which matches the review flow, and flagged it.

## Paper

Reviewer update: §10 tag now brief-62; the declaration list includes `typeIICharacterSumCorrected_obligation`, `typeIICharacterSumCorrected_holds` and the implication; and the bracket note records that the re-registered obligation is discharged and that all consumption sites survive. The `.docx` was regenerated, and the circulation copy is `Sophie Germain primes and the arithmetic input 24.docx` (18 pages, same format).

## Verdict

Full marks on the required work. The type-II engine (Theorem 26.6) is now discharged in its true form. The only error found was in the project's own registration; the downstream analysis and the book's deduction are unaffected.
