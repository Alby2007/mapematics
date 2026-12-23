# Brief 68: independent scoring results

Scored 2026-12-23 against `holdout/brief-68-expectations.md`, from a fresh fetch at `master` = `365afc5`. Builder: Claude Code. Tags: `brief-67` = `3536337`, pushed; `brief-68` exists only on the builder's machine.

## Checks

- History is linear from `3536337`.
- The spec, the Brief 67 scoring file and the paper `.docx` were committed byte-for-byte unchanged.
- Lean changes are confined to the new `Audit/ObligationAudit.lean` (560 lines), the baseline, the axiom audit, the fingerprint and `check.sh`. No earlier Lean file changed. No forbidden token: the closure walk reads `ConstantInfo` values directly, with no `unsafe` and no `set_option`.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18590 jobs). The fingerprint has 3399 entries, all earlier ones unchanged.
- **The obligation audit reproduces exactly**: regenerating it from the fresh clone gives `OBLIGATIONS_baseline.txt` byte for byte.
  - Its premises agree with the reviewer's closure walks for Briefs 65–67.
  - Its statuses agree with the holdout's expectations: theorem13_2 and siegelWalfisz open; corollary13_4 and smallConductorInput reduced; typeIICharacterSumCorrected proved; typeIICharacterSum open and documented as superseded.
  - It footnotes the four Chen distribution obligations as reduced only through their own bundle's projections, which is correctly called empty as mathematics.
- **Docs.** `docs/STATUS.md` (247 lines) matches the baseline. It lists the Brun survivor bound as the only unconditional lower bound and every conditional result with its exact hypotheses.
- **README.** The restructure is lossless. Every removed line reappears verbatim in the history section, except one sentence that understated which fingerprints `check.sh` checks. That sentence was corrected, which is legitimate.
- **Hygiene.**
  - The date fix touches only the living route document (headings 4.5l–4.5p, changed to their commit date).
  - The citation table found two more wrong pages (Lemma 7.1, Theorem 26.6) and one more mis-citation (Theorem 25.15).
  - The missing scoring files for Briefs 38–60 are listed.

## Defect: `check.sh` fails on a fresh clone

The new link checker (`tools/check_doc_links.py`, wired into `check.sh`) reports 2 broken references in a fresh clone: `lean/.lake/scratch/facts43.lean` and `foldercheck43.lean`, cited by the frozen `docs/sg_paper_facts.md`. Those files are gitignored scratch files that exist only on the builder's machine, so the checker passes there and fails everywhere else. `check.sh` stops with exit 1 before the obligation-baseline comparison. The reviewer ran the remaining steps by hand, and they pass.

The gate must be reproducible from a clean checkout. Fix in Brief 69's first workstream:
- resolve references against tracked files (`git ls-files`);
- allowlist gitignored scratch references explicitly, with a reason.

## Paper (reviewer's full read, and the five §24.2 items)

All five differences the builder listed are real, and the paper (version 30) now matches the Lean statements:

1. Theorem 28 now says "there are B, K > 0 …", with a sentence that the proof takes B = A + 3.
2. Hypothesis (S) now has the maximum over integers y in [√x, x].
3. Theorem 26 now covers every natural r.
4. (S), (M), (SW), (T) and Theorem 28 now say integers x.
5. §10 now names both folders and tag brief-68, and mentions the audit and `docs/STATUS.md`.

The reviewer's own read found and fixed:
- an out-of-date abstract (it stopped at Theorem 24);
- three out-of-date passages ("is the next phase", "the assembly work is ahead", "no such argument yet exists in the project");
- two list entries reading "the coprime large sieve is not itself proved", which seemed to contradict Theorem 22;
- the AI section, which credited only Devin;
- all 52 em dashes.

The long history paragraph after Theorem 22 is rewritten to a third of its length, keeping the hedges.

## WS4 assessment (for the next arc)

The extraction and inventory are thorough. The plan is sound, and two points from it settle the next briefs.

- **Plan risk 1 is settled: M′ is linear in M.** In the dyadic induction for Exercise 14.8, M enters only through the term with a > x^ε, which is at most c(k, A, ε)(M + 1)·x/(log x)^{A−k+1}. The inductive term contributes kε(1 − ε)^{−A′} times the inductive constant, with A′ = A − k + 1. The integral term contributes O(1/log x) times it. Choosing ε and x₀ in terms of k and A only, and the inductive constant B = 2c(M + 1) + (base case), closes the induction. The full sketch is in the Brief 69 spec.
- **Briefs D/E are probably unnecessary.** The plan says no opened source gives an elementary route to Σμ(n) ≪ x/(log x)^A. But the same dyadic induction proves it from the Prime Number Theorem with error x/(log x)^A, using μ log = −μ ∗ Λ = −μ ∗ (Λ − 1) − δ and Σ_{b≤y}(Λ(b) − 1) = ψ(y) − ⌊y⌋. And the Prime Number Theorem with that error is the case q = 1 of `siegelWalfisz_obligation`, already turned into θ-form by Brief 67. So the κ = −1 case would follow from Siegel–Walfisz plus elementary arguments, and `theorem13_2_obligation` would be discharged from `siegelWalfisz_obligation` alone, with no zero-free region formalised. This is the reviewer's derivation, a standard kind of argument, not a literature claim. It goes in Brief 70.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 (disk check) | done | Done (33 GB free) |
| WS1 audit and baseline | ~80% | Done; reproduces exactly |
| WS1 statuses consistent | ~70% | Yes; documentary gaps recorded, none substantive |
| WS2 STATUS and README | ~80% | Done, lossless |
| WS3 hygiene | ~85% | **Done, with one defect: the link check fails on a fresh clone** |
| WS4 extraction and inventory | ~85% | Done, thorough |
| WS4 plan | ~75% | Done; usable, and improved on review |
| No frozen edits, no changed obligations | ~95% | Confirmed |

## Failure modes

Number 5 (a gate that is not reproducible) was triggered in a mild form, by an environment-dependent link check rather than a flaky baseline. Nothing else was triggered.

## Verdict

Excellent consolidation, with one reproducibility defect in the new link check, to be fixed first in Brief 69. The obligation audit turns the project's honesty frame into a machine-checked gate.
