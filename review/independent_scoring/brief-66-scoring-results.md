# Brief 66: independent scoring results

Scored 2026-12-23 against `holdout/brief-66-expectations.md`, from a fresh fetch at `master` = `7d1487a`. Builder: Claude Code. The tag `brief-66` exists only on the builder's machine; `brief-65` = `cf1382c`, pushed.

## Checks

- History is linear from `cf1382c`. The only deletions are one README line, one INDEX line and the reviewer's own Brief 65 paper update.
- The spec, the Brief 65 scoring file and the paper `.docx` were committed byte-for-byte unchanged.
- `check.sh` gained only the fingerprint line. All Brief 60–65 files are untouched.
- `SmallConductor.lean` (753 lines) has LF line endings, no forbidden tokens, and no apostrophe-suffixed names.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18586 jobs). `check.sh` exits 0, with 3267 entries (29 new) and every earlier baseline unchanged.
- **Endpoints**, as printed by `#check`:
  - `smallConductorInput_of_corollary13_4 : corollary13_4_obligation → smallConductorInput_obligation`. The frozen obligation is proved exactly as stated.
  - `bombieriVinogradov_of_corollary13_4 : corollary13_4_obligation → [the Brief 65 statement]`, with B = A + 3.
- `#print axioms` gives the standard three.
- **Closures** (reviewer's walk, following theorem values): 61 declarations for the first endpoint and 566 for the second. The only obligation names are:
  - `corollary13_4_obligation`, the hypothesis;
  - `corollary13_4_obligation._proof_1`, which `#print` shows is `(1 + 1).AtLeastTwo`, a numeral instance proof;
  - `smallConductorInput_obligation`, which appears only as a statement that is proved (the first endpoint's conclusion, and an intermediate step of the second).
- **Records.** The register (§22) says "reduced, not discharged". `corollary13_4_obligation` is open, with the chain through Theorem 13.2 and Theorem 12.1 and the ineffectivity stated. The relation to `siegelWalfisz_obligation` is given in one paragraph, naming the differences in shape, with no implication claimed. The README sentence says the theorem is conditional on Corollary 13.4, which is not proved. Every "new" in the file is negated ("not new").
- **Corrections.** `docs/corrections.md` records three wrong page citations: Theorem 26.4 (the frozen file cites the one-based PDF page 292; the book page is 281), Corollary 13.4 (135, not 153) and Theorem 12.1 (118, not 131). The frozen files are unedited, as required. The reviewer's earlier briefs and scoring notes repeated two of these citations (p. 153 and p. 292). From now on, cite the corrected pages.

## Fidelity of the registration

This was the main risk. The registered statement (shown by `#print`) has:

- A, C ≥ 1 and 0 < ε ≤ 1/2, with K depending only on (A, C, ε) and uniform in x, q, a and m;
- 1 ≤ q ≤ (log x)^C, m ≥ 1, ω(m) ≤ exp((log x)^{1−ε}), and no condition on a;
- the sum of μ(n) over 1 ≤ n ≤ x with n ≡ a (mod q) and (n, m) = 1.

The builder reports the printed statement (book p. 135) as exactly these conditions, for every real x ≥ 2 and integer a. So the registration is implied by the book, weaker only in natural x ≥ x₀ and natural a.

**The reviewer's own draft in the brief had A, C > 0 and ε ∈ (0, 1), which is stronger than the book.** The builder caught this and registered the book's conditions instead, which is exactly what the fidelity rule asked for. The reviewer cannot see the page and relies on the builder's transcription here, as in earlier WS0s.

**Numerical sanity.** For x = 10⁷, all q ≤ 20, all a and m ∈ {1, 2, 6, 30, 210, 2310}, the largest |Σ_{n≤y}| over y ≤ x is 5631, against √x ≈ 3162 and x/(log x)² ≈ 38,492. That is consistent with the statement (a proved theorem in the book).

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 / WS0 | done | Done, with three page corrections |
| WS1 registration faithful | ~85% | **Done, and more faithful than the brief's draft** |
| WS2 opening, class split, scale bounds | ~85% | Done (the book's sketch, which matches the brief's route) |
| WS2 first endpoint closed | ~80% | **Done** |
| WS3 composition and closure clean | ~90% | Done |
| WS4 records honest | ~95% | Done |
| No extra hypotheses or frozen edits | ~95% | Confirmed |

## Failure modes

None triggered.

## Verdict

Full marks. The project's Bombieri–Vinogradov theorem for Λ now rests on one unproved input, Koukoulopoulos' Corollary 13.4 (Möbius sums in progressions, with a coprimality condition, at log-power moduli). The book proves that statement from Theorem 13.2 and Siegel–Walfisz, and Brief 66 writes out the step from it to Theorem 26.4 that the book leaves as an exercise. What remains below it is Theorem 13.2 (a Halász-type mean-value theorem) and Siegel–Walfisz itself: zero-free regions for L-functions and Siegel's theorem.
