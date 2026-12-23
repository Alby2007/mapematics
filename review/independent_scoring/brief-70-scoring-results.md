# Brief 70: independent scoring results

Scored 2026-12-23 against `holdout/brief-70-expectations.md`, from a fresh fetch at `master` = `8315858`. Builder: Claude Code. Tags: `brief-69` = `a170ad8`, pushed; `brief-70` exists only on the builder's machine.

## Checks

- History is linear from `a170ad8`.
- The spec, the Brief 69 scoring file and the paper `.docx` (version 31) were committed byte-for-byte unchanged.
- Lean changes:
  - the new `MoebiusPNT.lean` (1165 lines);
  - a new `Audit/ObligationAuditRun.lean`, a reusable audit runner that leaves the fingerprinted Brief 68 and 69 lists untouched;
  - the axiom audit, the fingerprint, one line in `check.sh`, and the baseline (17 lines added, one changed).
- Both new files have LF line endings, no forbidden tokens and no apostrophe-suffixed names.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18598 jobs).
- `check.sh` exits 0 on the reviewer's fresh clone: 3597 fingerprint entries, all earlier ones unchanged, and 0 broken links.
- **Statements** (`#print` and `#check`):
  - `pntLogPowerError` says: for every A > 0 there is C with |ψ(y) − y| ≤ C y/(log y)^A for every real y ≥ 2, using mathlib's `Chebyshev.psi`. It is a named Prop, not an obligation, and true by the Prime Number Theorem with error term.
  - `moebius_sum_le_of_pnt`, `theorem13_2_case_neg_one_of_pnt` (exactly `theorem13_2_case (-1)`), `theorem13_2_obligation_of_siegelWalfisz` and `bombieriVinogradov_of_siegelWalfisz` match the spec.
  - The reviewer independently assembled `theorem13_2_obligation` from Siegel–Walfisz in one line, from `theorem13_2_obligation_iff`, `theorem13_2_kappa_zero` and the new κ = −1 theorem. It type-checks.
- `#print axioms` gives the standard three.
- **Audit.**
  - The only changed status line is `theorem13_2_obligation`, from open to reduced. `pntLogPowerError` is reduced, and `siegelWalfisz_obligation` is open.
  - `bombieriVinogradov_of_siegelWalfisz` has premises exactly `[siegelWalfisz_obligation]`. Its closure contains `pntLogPowerError`, `primeInputForThm13_2`, `theorem13_2_obligation`, `corollary13_4_obligation` and `smallConductorInput_obligation` only as proved statements, with nothing unjustified.
- **Records.** Every docstring that mentions effectivity says "no constant downstream of it is effective". The Möbius route is attributed to the reviewer's sketch as "a standard kind of elementary argument, … not new mathematics". The README says "conditional on the Siegel–Walfisz theorem alone, which is not proved here and is ineffective". The WS0 extraction records that the book derives no log-power saving for Σμ(n).

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 / WS0 | done | Done |
| WS1 pntLogPowerError from SW | ~85% | Done |
| WS2 Möbius bound | ~75% | **Done**, with no loss of exponent (ε = 1/(32·2^A)) |
| WS3 κ = −1 case and the discharge | ~60% | **Done** |
| Final BV endpoint on SW alone | ~60% | **Done** |
| Audit statuses as predicted | ~90% | Exactly as predicted |
| WS4 records honest | ~95% | Done |

## Failure modes

None triggered.

## Verdict

Full marks. The arc that began at Brief 61 is complete. The Bombieri–Vinogradov theorem for Λ (in the Δ_Λ form, with the maximum over y ≤ x) is machine-checked conditional on one named input, `siegelWalfisz_obligation`, which records Koukoulopoulos' Theorem 12.1. Everything between that input and the theorem is formalised: the large sieve, Perron, the type-II and type-I estimates, Vaughan, the small-conductor reduction, Corollary 13.4, both cases of Theorem 13.2 used, and the Möbius bound. The plan's zero-free-region briefs were not needed. What remains below the theorem is Siegel–Walfisz itself, whose proof needs zero-free regions for Dirichlet L-functions and Siegel's ineffective theorem.
