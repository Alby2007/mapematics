# Brief 69: independent scoring results

Scored 2026-12-23 against `holdout/brief-69-expectations.md`, from a fresh fetch at `master` = `a170ad8`. Builder: Claude Code. Tags: `brief-68` = `365afc5`, pushed; `brief-69` exists only on the builder's machine.

## Checks

- History is linear from `365afc5`.
- The spec, the Brief 68 scoring file and the paper `.docx` (version 30) were committed byte-for-byte unchanged.
- Lean changes:
  - the new `MeanValueElementary.lean` (2024 lines);
  - a new `Audit/ObligationAuditLater.lean` that extends the audit's headline list without editing the fingerprinted Brief 68 file;
  - the axiom audit, the fingerprint, `check.sh` (one line) and the baseline (four lines added, none changed).
- Both new files have LF line endings, no forbidden tokens and no apostrophe-suffixed names.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18594 jobs).
- **`check.sh` exits 0 on the reviewer's fresh clone.** The link checker now resolves against tracked files and reports 0 broken references in 58 files, so the Brief 68 defect is fixed. The fingerprint has 3533 entries, all earlier ones unchanged.
- **Statements** (`#check` and `#print`):
  - `exercise14_8_linear` has exactly the brief's shape. c₁ and c₂ are existential **before** f and M, so the constant is genuinely c₁M + c₂ with c₁, c₂ depending only on (k, A).
  - `tauK` is the multiplicative function with τ_k(p^e) = binom(k + e − 1, e). The file proves `tauK 1 n = 1` and `tauK 2 n = d(n)`.
  - `theorem13_2_case κ` is the frozen obligation's body at a fixed κ, verbatim.
  - `theorem13_2_obligation_iff : theorem13_2_obligation ↔ theorem13_2_case 0 ∧ theorem13_2_case (-1)`.
  - `example : theorem13_2_case 0 := theorem13_2_kappa_zero` type-checks for the reviewer, so the proved statement is exactly the κ = 0 instance.
  - K depends only on J and C, uniformly in f and Q, as the quantifier order requires.
- `#print axioms` gives the standard three. The baseline shows both new headlines with no premises and an empty closure of named hypotheses.
- **Records.** `theorem13_2_obligation` is still reported open, with the κ = 0 half proved. The README sentence says exactly that, and "new" appears only in negation.

## Differences from the printed exercise (recorded by the builder in §26.2)

- A ≥ k instead of A > 0. That costs nothing, since for A < k − 1 the printed bound is weaker than the trivial one.
- Strong induction instead of dyadic induction.
- Natural x only.

None affects the obligation's κ = 0 case, which is proved for all x ≥ 2, beyond the obligation's range.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 | done | Done (the first push retried after a network failure) |
| WS0 gate reproducible | ~95% | **Done, confirmed on the reviewer's fresh clone** |
| WS1 Λ_f, τ_f, r_f, (14.2) | ~70% | **Done** (Λ_f by recursion and uniqueness; the r_f bound through a finite Euler product) |
| WS2 exercise14_8_linear | ~55% | **Done** (and a version for every k ≥ 1) |
| WS3 kappa-zero endpoint | ~50% | **Done, exact instance** |
| WS4 records honest | ~95% | Done |
| No frozen edits | ~95% | Confirmed |

## Failure modes

None triggered.

## Verdict

Full marks. Half of `theorem13_2_obligation` is now proved unconditionally, by elementary means. The κ = −1 half, via the Möbius sum from the Prime Number Theorem with log-power error (the case q = 1 of Siegel–Walfisz), is Brief 70.
