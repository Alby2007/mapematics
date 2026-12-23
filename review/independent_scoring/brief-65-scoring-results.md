# Brief 65: independent scoring results

Scored 2026-12-23 against `holdout/brief-65-expectations.md`, from a fresh fetch at `master` = `cf1382c`. Builder: Claude Code. The tag `brief-65` exists only on the builder's machine; `brief-64` = `3372b8d`, pushed.

## Checks

- History is linear from `3372b8d`.
- Deletions: one line each in the README and INDEX, plus the reviewer's own Brief 64 paper update.
- `check.sh` gained only the fingerprint line. `KFrameInterface.lean` (with the frozen obligation), `TypeI.lean`, `Vaughan.lean` and `AnalyticObligations.lean` are untouched.
- The spec and the Brief 64 scoring file were committed byte-for-byte unchanged.
- No forbidden tokens. `BVAssembly.lean` (1227 lines) uses LF line endings.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18584 jobs). `check.sh` exits 0, with 3238 fingerprint entries and every earlier baseline unchanged.
- **Endpoint**, as printed by `#check`:

  `bombieriVinogradov_of_smallConductorInput : smallConductorInput_obligation → ∀ A ≥ 1, ∃ B K, 0 < K ∧ ∃ x₀, ∀ x ≥ x₀, ∀ Q, Q ≤ √x/(log x)^B → Σ_{q≤Q} maxDiscrepancy Λ x q ≤ K·x/(log x)^A`.

  The proof takes B = A + 3, the book's range in (26.5). The maximum is over all y ≤ x and all a coprime to q, which is slightly stronger than the book's window √x ≤ y ≤ x.
- `#print axioms` gives the standard three.
- **Closure** (reviewer's proof-term walk): 530 project declarations. The **only** obligation-like name is `smallConductorInput_obligation`, which enters as the hypothesis. No Blueprint, no Conditional file and no other obligation appear.
- The register (§21.2–21.3) and README are honest. The small-conductor obligation is open, not discharged, and used only as the hypothesis. `wellFactorableBV_obligation`, `typeI_obligation`, `ChenWeightedSieveInput` and the superseded type-II registration are all unchanged, with reasons. The README says "conditional on the small-conductor input … no evidence toward the conjecture".

## Is the hypothesis satisfiable? (reviewer check)

A conditional theorem is empty if its hypothesis is false, and the project has already had one misregistered obligation (Brief 62). The frozen `smallConductorInput_obligation` quantifies over **all** characters mod q ≤ (log x)^C, **including the principal ones**, with V ≥ e^{√log x}. The reviewer computed Λ♭ to x = 2·10⁶ (U = V ≈ 45):

- For a non-principal character mod 3, the windowed maximum is about 1.3·10³, which is tiny.
- For principal characters mod q = 1, 3, 4 and 5, the maxima are about 0.07x to 0.18x.

This is consistent with the theory. Σ_{n≤y} Λ♭(n) ≈ y[(M′(V) + 1) − log(y/U)·M(V)], where M(V) = Σ_{d≤V} μ(d)/d and M′(V) = Σ_{d≤V} μ(d) log d/d. With V = e^{√log x}, the classical zero-free region gives M(V) ≪ exp(−c(log x)^{1/4}), which is eventually below every power of log x, but only at astronomically large x. The condition V ≥ e^{√log x} is exactly what makes this work. So the obligation is **plausible and not refuted**. Numerics at reachable x cannot confirm a statement of this strength either way. Confirming the shape against p. 292, and that Koukoulopoulos' Theorem 26.4 includes principal characters, should be a WS0 item of any brief that touches the obligation.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 / WS0 | done | Done. The book states BV as π(y; q, a) − li(y)/φ(q) (Theorem 18.9, p. 189). The Δ_Λ form (26.5) has B = A + 3, and the project correctly targets it without a PNT hypothesis |
| WS1 linearity, expansion, reduction | ~80% | Done |
| WS2 small y and small conductors | ~75% | Done |
| WS2 large conductors | ~70% | Done |
| WS3 conditional theorem | ~55% | **Done** |
| WS4 records honest | ~95% | Done |
| No extra hypotheses or obligation edits | ~95% | Confirmed by the closure walk |

## Failure modes

None triggered.

## Verdict

Full marks. The project now has a machine-checked proof that the Bombieri–Vinogradov theorem for Λ (in the Δ_Λ form, with B = A + 3 and the maximum over all y ≤ x) follows from exactly one named, unproved input: the small-conductor estimate, Theorem 26.4, of Siegel–Walfisz strength. Everything else in Koukoulopoulos' proof is machine-checked with explicit constants. What remains is that input. Proving it would mean formalising Siegel–Walfisz (zero-free regions and Siegel's theorem), which is ineffective. That is a different order of difficulty from everything so far.
