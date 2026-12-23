# Brief 64: independent scoring results

Scored 2026-12-23 against `holdout/brief-64-expectations.md`, from a fresh fetch at `master` = `3372b8d`. Builder: Claude Code. The tag `brief-64` exists only on the builder's machine, at `3372b8d`, and was not pushed. `brief-63` = `e7c2335`, pushed.

## Checks

- History is linear from `e7c2335`.
- Deletions: one line each in the README and INDEX, plus the reviewer's own Brief 63 paper update.
- `check.sh` gained only the fingerprint line. `KFrameInterface.lean`, `TypeII.lean`, `Vaughan.lean` and `AnalyticObligations.lean` are untouched.
- The spec and the Brief 63 scoring file were committed byte-for-byte unchanged.
- No forbidden tokens. `TypeI.lean` uses LF line endings.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18582 jobs). `check.sh` exits 0, with 3198 fingerprint entries and every earlier baseline unchanged.
- Definitions, as printed by `#print`:
  - `apDiscrepancy f y q a` = Σ_{1≤n≤y, n≡a (q)} f(n) − φ(q)⁻¹ Σ_{1≤n≤y, (n,q)=1} f(n). This is the book's Δ_f (p. 278), with the coprime mean.
  - `maxDiscrepancy f x q` = the maximum over y ≤ x and over a coprime to q. The set of a is all coprime residues mod q (with 1 added only to make the set non-empty), so the maximum is not degenerate.
  - `lambdaSharpBook U V` = μ_{≤V} ∗ log − (Λ_{≤U} ∗ μ_{≤V}) ∗ 1. This is the book's Λ♯, which excludes Λ_{≤U}.
  - `logPowSeq v` = (log n)^v.
- Endpoints, as printed by `#check`:
  - **`theorem26_2_holds`**: for v ≥ 0, f supported on [1, D], x ≥ 2, q ≥ 1 and (a, q) = 1, ‖Δ_{f ∗ log^v}(x; q, a)‖ ≤ 2(log x)^v Σ‖f‖.
  - **`corollary26_3_holds`**: for U, V ≥ 1, x ≥ 2 and q ≥ 1, maxDiscrepancy(Λ♯) ≤ 3·UV log x. The book has no UV ≤ x hypothesis, and neither does the theorem.
  - **`lambdaSharp_apDiscrepancy_le`**: for the project's Λ − Λ♭, the bound is 5·UV log x.
  - **`sum_maxDiscrepancy_lambdaSharpBook_le`** (26.9): 3Q·UV log x.
  - **`sum_maxDiscrepancy_truncMangoldtBelow_le_sqrt`** (26.7): for 0 ≤ U ≤ √x, the bound is (log 4 + 4)·Q√x, at the book's Chebyshev strength.
- `#print axioms` gives the standard three for the three endpoints sampled.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 | done | Done; `brief-63` tag pushed |
| WS0 extraction | done; Δ uses the coprime mean (~70%) | Done; coprime mean confirmed. The Λ♯ difference was found and both versions formalised |
| WS1 class counts and interleaving | ~85% | Done |
| WS2 type-I estimate | ~85% | Done, in the book's more general (log)^v form, plus a sharper constant-1 variant |
| WS3 pieces, Corollary 26.3, summed forms | ~80% | Done, including both (26.7) forms |
| WS4 no false discharge | ~95% | Done; `typeI_obligation` stays open and unchanged |
| Lines | 500–1000 | 971 |

## Failure modes

None triggered. Brief 63's objects were reused and not redefined. Δ matches the book. Corollary 26.3 is proved for the book's Λ♯, and the project's version is proved separately. No apostrophe-suffixed names. No stall.

## Verdict

Full marks. Both halves of the Bombieri–Vinogradov argument for the primes are now machine-checked with explicit constants: the type-I half here, and the type-II half (Corollary 26.7) in Brief 63. What separates them from the full theorem is the small-conductor limb (Theorem 26.4, Siegel–Walfisz strength) and the assembly itself: the character expansion of Δ for Λ♭, the conductor split and the final parameter choice. The assembly is now a natural conditional brief.
