# Brief 67: independent scoring results

Scored 2026-12-23 against `holdout/brief-67-expectations.md`, from a fresh fetch at `master` = `3536337`. Builder: Claude Code. Tags: `brief-66` = `7d1487a`, pushed; `brief-67` exists only on the builder's machine.

## Checks

- History is linear from `7d1487a`. The only deletions are one README line, one INDEX line and the reviewer's own Brief 66 paper update.
- The spec, the Brief 66 scoring file and the paper `.docx` were committed byte-for-byte unchanged.
- `check.sh` gained only the fingerprint line, and no earlier Lean file changed.
- `MoebiusProgressions.lean` (2039 lines) has LF line endings, no forbidden tokens and no apostrophe-suffixed names.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18588 jobs). `check.sh` exits 0, with 3354 entries (87 new) and every earlier baseline unchanged.
- **Endpoints**, as printed by `#check`:
  - `corollary13_4_of_theorem13_2 : theorem13_2_obligation → siegelWalfisz_obligation → corollary13_4_obligation`;
  - `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`, with the spec's statement;
  - `primeInputForThm13_2_of_siegelWalfisz`, the WS3 step;
  - `corollary13_4_of_theorem13_2_and_primeInput`, the WS2 intermediate endpoint, correctly labelled as such.
- `#print axioms` gives the standard three.
- **Closures** (reviewer's walk): 136 declarations for the Corollary 13.4 endpoint and 694 for the Bombieri–Vinogradov endpoint. The only obligation names are:
  - the two hypotheses, `theorem13_2_obligation` and `siegelWalfisz_obligation`;
  - `corollary13_4_obligation` and `smallConductorInput_obligation`, which appear only as statements that are proved;
  - two auto-generated `._proof_1` numeral instances.
- **Records.** The register (§23) says `corollary13_4_obligation` is reduced, not discharged. `siegelWalfisz_obligation` is open and now the only prime-distribution input. The register says "only prime input" describes the hypotheses, and that Theorem 13.2 is analytic. The README names both inputs and says neither is proved.

## Fidelity of the registration

The main risk. Here are `#print theorem13_2_obligation` and WS0's verbatim extraction (pp. 130–134), compared clause by clause:

| Clause | Book | Registered | Direction |
|---|---|---|---|
| f | multiplicative, |f| ≤ τ_k (13.2) | multiplicative, ‖f n‖ ≤ 1 | k = 1 fixed (specialisation) |
| (13.1) | Σ_{p≤x} f(p) log p = κx + O_A(x/(log x)^A) for x ≥ Q, each A > 0 | the same, with C(A) the constant for each A, real x ≥ Q | equal |
| κ | complex, fixed | κ ∈ {0, −1} | specialisation |
| Q | real, Q ≥ 2 | real, Q ≥ 2 | equal |
| ε, J | ε > 0, J ∈ ℕ | ε > 0, J ≥ 1 | J ≥ 1 is weaker |
| Main terms | each carries 1/Γ(κ − j), j < J | absent | vanish at κ ∈ ℤ≤0 (Remark 13.3 says so explicitly) |
| Error | x (log Q)^{2k+J−1}/(log x)^{J+1−Re κ} | x (log Q)^{J+1}/(log x)^{J+1−κ} | equal at k = 1 |
| Range | real x ≥ e^{(log Q)^{1+ε}} | natural x in the same range | weaker |
| Constant | depends on k, J, ε and the (13.1) constant at one A | ∃K after ε, J, κ and the whole function C, uniform in f and Q | weaker |

**Verdict: implied by the printed theorem.** The point to watch was whether (13.2) is a bound on f or on Λ_f. If it bounded Λ_f, dropping it in favour of |f| ≤ 1 would have made the registration stronger. The book's (13.2) is |f| ≤ τ_k, which is exactly |f| ≤ 1 at k = 1. So the registration is faithful. The reviewer relies on the builder's transcription of the pages, as in earlier WS0s.

**siegelWalfisz_obligation against Theorem 12.1.** The builder's clause-by-clause table matches the frozen statement. The registered c may depend on A (weaker), x is natural (weaker), and li is from 2 as in the book (p. xii). So the obligation is implied by the book, and no new prime input was registered.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 / WS0 | done | Done, all pages cited |
| WS0 item 4: SW implied by Theorem 12.1 | ~85% | **Yes** |
| WS1 registration faithful | ~75% | **Yes** |
| WS2 intermediate endpoint | ~70% | Done |
| WS3 prime input from SW | ~50% | **Done** |
| Final endpoints | ~45% | **Done** |
| WS4 records honest | ~95% | Done |
| No extra hypotheses or frozen edits | ~95% | Confirmed |

## Failure modes

None triggered.

## Note for Alby

The builder reports that the C: drive dropped to about 5 MB free during the run, and was at about 1.6 GB afterwards. The Lean build cache is large. Free some space before the next brief, or a build may fail partway through.

## Verdict

Full marks. The Bombieri–Vinogradov theorem for Λ is now machine-checked conditional on two named inputs:

- the Siegel–Walfisz theorem in its classical form (π(x; q, a) against li(x)/φ(q)), which is the only hypothesis that mentions primes;
- the case k = 1, κ ∈ {0, −1} of Koukoulopoulos' Theorem 13.2, a mean-value theorem for multiplicative functions whose proof uses complex analysis and the non-vanishing of ζ on Re s = 1.

Everything between those inputs and the theorem is formalised, including a partial-summation step the book leaves to the reader.
