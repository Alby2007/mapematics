# Math Atlas: Brief 62

The corrected type-II obligation, and the consumption re-audit at the true bracket

This is a **correction-and-audit brief**. Brief 61 proved Koukoulopoulos' Theorem 26.6 as `typeIICharacterSum_holds_QsqrtM`, with bracket `√(MN) + Q√M + Q√N + Q²` and C = 150. It also found that the frozen registration `typeIICharacterSum_obligation` (Brief 60, `KFrameInterface.lean`) misread the source: it has `√(MQ) + √(NQ)`, where p. 283 prints `√M·Q + √N·Q`. The frozen form is strictly stronger than the theorem, and the reviewer's numerical test (`review/independent_scoring/typeII-bracket-test.py`) indicates that it is false.

This brief does three things:

- it registers the corrected obligation alongside the frozen one, following the `largeSieve_obligation` → `largeSieveUniform_obligation` precedent;
- it discharges the corrected obligation;
- it re-audits every place where the project's analysis used the wrong bracket.

The honesty frame is unchanged. Theorem 26.6 is a general-sequence inequality, not a distribution estimate, and nothing about primes is proved. The Brun survivor lower bound remains the project's only unconditional lower-bound result.

## Step 0. Push the preceding state

Verify that `git status` shows only the reviewer files listed in T0. Push `master` (never force); if the push is rejected, stop and report. Then push the `brief-61` tag (at `cfd0eca02f3147340fa23c46a51191dced46170b`) and verify both with `git ls-remote`. For this brief's own tag `brief-62`, create it locally at the end and **do not push it** until the reviewer asks.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-62.md`;
- `review/independent_scoring/brief-61-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`. This is the reviewer's paper update for Brief 61: Lemma 23 (Perron), Theorem 24 (type-II), and the bracket note.

## Workstream 1. The corrected obligation (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/TypeIIBridge.lean`. It is the analogue of `LargeSieveBridge.lean`. **`KFrameInterface.lean` is not touched.**

1. **`typeIICharacterSumCorrected_obligation : Prop`.** Copy `typeIICharacterSum_obligation` exactly (the `∃ C`, the binders, the hypotheses, the left side), with the single change that the bracket becomes

   `Real.sqrt ((M : ℝ) * N) + (Q : ℝ) * Real.sqrt M + (Q : ℝ) * Real.sqrt N + (Q : ℝ) ^ 2`.

   The docstring must quote the source page verbatim (p. 283, with the radicals' extents as recorded in `docs/sg_character_large_sieve.md` §17.2), state the relationship to the frozen registration, and classify the statement honestly. It is not a genuine analytic input, since its only non-elementary input is the machine-checked character large sieve.
2. **`typeIICharacterSum_obligation_implies_corrected : typeIICharacterSum_obligation → typeIICharacterSumCorrected_obligation`.** Same C. The pointwise comparison is √(MQ) ≤ Q√M and √(NQ) ≤ Q√N for Q ≥ 1. This records the logical relationship machine-checked, exactly as `largeSieve_obligation_implies_uniform` does.
3. **`typeIICharacterSumCorrected_holds : typeIICharacterSumCorrected_obligation`.** Witness C = 150, using `typeIICharacterSum_holds_QsqrtM`. This is a few lines; no new mathematics.
4. **Stretch (optional, stop-and-report if it fractures): `not_typeIICharacterSum_obligation : ¬ typeIICharacterSum_obligation`.** This is worth attempting only if a clean counterexample family can be written with explicit constants. Suggested family: g = δ₁ (N = 1); f a sum of non-principal characters modulo primes up to Q; M = Q⁴; and the lower bound LHS ≥ Σ_p \|Σ_{χ≠χ₀} S_χ\|, whose sum evaluates through orthogonality. The reviewer's numerics are in `review/independent_scoring/typeII-bracket-test.py`.
   - Budget: about 300 lines. If the asymptotic bookkeeping exceeds that, stop, record the attempt, and leave the frozen obligation as "not discharged, very probably false (numerical evidence)".
   - Do not let this stretch delay WS2.

Fingerprint and axiom-audit all new declarations; the expected axioms are the standard three. Wire the file into `check.sh`.

## Workstream 2. The consumption re-audit at the true bracket (documentation, own commits)

Every place where the project's analysis used the bracket `√(MQ) + √(NQ)` must be re-derived with `Q√M + Q√N`. The reviewer's grep at `cfd0eca` found these sites in `docs/sg_character_large_sieve.md`. Re-run the grep yourself (patterns: `√(MQ)`, `√MQ`, `sqrt (M * Q)`, `Real.sqrt ((M : ℝ) * Q)`) and audit every hit, not only these:

| Line (approx.) | Section | Use |
|---|---|---|
| 2534 | §14 | statement of 26.6 as first extracted |
| 3200, 3251 | §15.1 | the extraction and the proof's final step |
| **3469** | **§15.5.1** | **the conductor-multiplicity argument.** This is the one substantive consumption: per-m applications of 26.6, summed over m ≤ Q with weight 1/φ(m) |
| 3822 | §16.1 | the typed contract description |

For each site, write in a new §18 of `docs/sg_character_large_sieve.md`:

1. the claim as originally written;
2. the claim re-derived with the corrected bracket;
3. a verdict: **survives unchanged**, **survives with a changed cost** (state which), or **fails** (stop and report).

**The reviewer's expectation for §15.5.1, to be checked and not copied.** In the per-m application the modulus range becomes Q/m. The corrected term Q√M then becomes (Q/m)√M, and with weight 1/φ(m) it carries Σ_m 1/(mφ(m)), which converges. The Q²-piece carries Σ 1/(m²φ(m)), also convergent. Only the √(MN)-piece picks up Σ 1/φ(m) ≪ log Q. The conclusion "one logarithm, absorbed" would then survive. Verify this against the actual arrangement in §15.5.1, including how Q enters per conductor. If the per-m modulus range is not Q/m, redo the arithmetic from the source.

Then re-check the **Brief 60 consumption audit** (§16.3). It traces the Chen chains against the typed *distribution* obligations (`wellFactorableBV_obligation` and the others), not against 26.6 directly. So answer one question explicitly: does any step of the supply-side derivation that turns 26.6 + 26.4 into those obligations, as costed in §16.4, depend on the √(MQ) shape? Use the book's own deduction (Koukoulopoulos ch. 26, the Bombieri–Vinogradov proof via dyadic q ∼ R with weight 1/q). That deduction uses 26.6 in the form the book prints, Q√M. Open it at the page and confirm. Record the answer with the page reference.

Hard rule: the audit output is the list of sites with their verdicts. If any verdict is "fails", stop and report. Do not repair a consumption by strengthening an input.

## Workstream 3. Errata and registers (own commits)

1. `docs/corrections.md`: an entry dated today for the Brief 60 registration error. Give the frozen obligation's name and file, the misread bracket, the source page and the true bracket, the evidence (Brief 61 §17.2 glyph check and the reviewer's numerical test), and the corrected registration. Frozen material stays untouched; the entry is the correction.
2. Obligation register (§17.5 and its successor in §18): mark `typeIICharacterSumCorrected_obligation` as **discharged** by `typeIICharacterSumCorrected_holds`. Mark `typeIICharacterSum_obligation` as **superseded, not discharged**, and as false if the WS1 stretch landed.
3. `lean/PsiQ2/ARCHITECTURE.md`: add `TypeIIBridge.lean`, and the missing `ChenDominance` entry noted in Brief 61.
4. `docs/INDEX.md`, the notebook's Brief-62 section, the route pointer (the next `4.5` note in `docs/sg_lower_bound_route.md`), and one accurate README sentence.

## Workstream 4. Freeze (own commits)

1. `FINGERPRINT_brief62.txt` for exactly the new declarations, wired into `check.sh`. The axiom audit must be extended to all of them.
2. Full `check.sh`; report `CHECK_EXIT`.
3. Local tag `brief-62`. Do not push it.

## Constraints

- Zero `sorry`, zero proof artifacts, probe-first: the standing discipline in `AGENTS.md`.
- **No edit to any fingerprint-pinned declaration or frozen document.** `KFrameInterface.lean` and `typeIICharacterSum_obligation` stay exactly as they are; the correction lives alongside them and in `corrections.md`.
- Anti-loop rule: after three failed compiles on one goal, split it into a helper. After three more, stop and report the goal state verbatim.
- LF line endings. Write nothing outside the repository. Make small green commits. Never rebase, amend or force-push.
- Literature claims require opened sources (AGENTS.md rule 5). The WS2 question about the book's BV deduction must be answered from the page, not from memory.

## Out of scope

- Any new analytic work: Vaughan's identity, the type-I sums, Theorem 26.4, Siegel–Walfisz.
- Changing the K-frame decision or the Chen assembly.
- The paper (the reviewer updates it at review).

## Report

- WS1 declarations with their exact statements.
- The WS1 stretch outcome: proved, or stopped with the reason.
- WS2: the site list with each verdict, and the answer to the 26.4 + 26.6 supply-side question with its page reference.
- WS3 entries.
- Freeze results, commit hashes, and the local tag.
