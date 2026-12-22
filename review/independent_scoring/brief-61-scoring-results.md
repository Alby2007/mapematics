# Brief 61: independent scoring results

Scored 2026-12-22 from a fresh fetch at `master` = `cfd0eca`. The tag `brief-61` exists only on Devin's machine, at `cfd0eca`, and was not pushed, as instructed. `brief-60` = `c05f299`, unmoved.

## Checks

- History is linear: `brief-60` → `333c8fb` (WS1) → `3f20624` (Checkpoint 1) → `cfd0eca`.
- The diff since Checkpoint 1 has 2 deletions: one line each in the README and `docs/INDEX.md`, both text edits.
- `KFrameInterface.lean` is untouched since `brief-60`, so the frozen obligation is unchanged.
- The three reviewer files (handover, bracket test, checkpoint 1) were committed byte-for-byte unchanged.
- The added Lean lines contain no `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `set_option`, skipKernel or `axiom`. All Lean files use LF line endings.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18576 jobs here; Devin reported 18579). `check.sh` exits 0. The brief-60 baseline (2898 entries) is unchanged, and the brief-61 baseline has 3024 entries.
- Endpoint, as printed by `#check`:

  `typeIICharacterSum_holds_QsqrtM`: 1 ≤ M, 1 ≤ N, 2 ≤ x, 1 ≤ Q, f supported on [1, M], g on [1, N] ⟹ Σ_{q≤Q} (q/φ(q)) Σ_{χ primitive} maxTruncatedCharSum q x (f∗g) χ ≤ 150·(√(MN) + Q√M + Q√N + Q²)·log x·‖f‖₂‖g‖₂.

  The binders and hypotheses are identical to the frozen obligation, and only the bracket differs, as directed. `maxTruncatedCharSum` is the maximum over y ≤ x of \|Σ_{n≤y} c(n)χ(n)\|, and `dirichletConvC` is the Dirichlet convolution.
- `#print axioms` gives [propext, Classical.choice, Quot.sound].
- Dependency closure (reviewer's proof-term walk): 230 project declarations, in Analytic (Perron, the large-sieve chain), TypeII, CharacterTransfer, and the definitions in KFrameInterface and CharacterObligations. No obligation Prop is used. The only non-elementary input is `characterLargeSieve_primary`, which is unconditional and is Theorem 21 of the paper.

## The bracket question

Devin read the source PDF at the glyph level. Koukoulopoulos' Theorem 26.6 (p. 283 of the preliminary version) prints √M·Q and √N·Q, with the radicals covering only M and N. The frozen `√(MQ)`/`√(NQ)` was a misreading of where each radical's bar ends. This agrees with the reviewer's numerical test and with the proof arrangement.

The frozen obligation is correctly recorded as **not discharged** in the obligation register (§17.5), the notebook, the README and the route pointer. Nothing downstream was touched.

## Scores

| Item | Result |
|---|---|
| WS1 Perron lemma | Done; verified at `333c8fb`. Constant 2. 1499 lines against an estimate of 500–1000 |
| WS2 truncation and expansion | Done |
| WS3 mean-square assembly | Done |
| WS4 the discharge | Done in corrected form, C = 150 explicit (≈ 139.8 needed). The frozen form is not provable and was correctly not claimed |
| WS5 freeze | Done: fingerprint, axiom audit (126 new declarations, all standard), documentation, ARCHITECTURE entries |
| Process | One stall (the field_simp loop) needed a new chat. After the handover there were no stalls, and the costing was reported honestly, with a self-corrected notebook claim |

## Open items for the next brief

1. **Correct the frozen obligation.** Register `typeIICharacterSum_obligation_corrected` (Q√M form) as a new declaration. The old Prop stays frozen, marked as a mis-extraction. Then re-run the Brief 60 consumption audit (the "typed junction, no deficit" paper commit) against the corrected bracket. Q√M is the standard form of this bound, so downstream consumption is expected to survive, but this must be checked.
2. Push the `brief-61` tag after this scoring.
3. Add the missing `ChenDominance` module-map entry (minor).
4. Paper: add the type-II character sum as a new numbered theorem, with the erratum about the bracket noted.
