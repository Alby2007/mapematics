# Brief 112: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `e64205d`.

## Verdict

**Full marks on the Lean and the repair; one records correction for the next T0.** The defect is now in the library as a theorem, the corrected hypothesis is the old body plus `ε < θ` and nothing else, the 3/11 count is re-derived from it with the one added argument, and the corrected hypothesis is proved satisfiable (true for every θ ≤ 1/2, premise-free). The audit has one row that omits a finding already recorded in the library (below).

## Checks

| Check | Result |
|---|---|
| History | linear from `3b57709`, 8 commits, 0 merges |
| T0 `c33ed31` | spec and Brief 111 scoring byte-identical (`cmp`) |
| Lean changes | added: `WellFactorableHypBounded.lean`, `ChenCount311Bounded.lean` (187 lines), `WellFactorableHalf.lean` (169 lines), `Audit/ObligationAuditBrief112.lean`; modified: `AxiomAudit.lean` (12 `#print` lines appended, none removed), `check.sh` (one fingerprint line), `scripts/obligation_audit.lean` (import and command bump). No frozen file touched |
| `lake build` | 18837 jobs, OK |
| `check.sh` | `PsiQ2 integrity checks passed`, `CHECK_EXIT:0`; fidelity 56 items, up to date |
| Paper | not edited by the builder |

## My own Lean checks (`/tmp/fx112.lean`, against the built library)

- **The corrected body.** `wellFactorableLevelBounded_obligation` differs from the old body only by `ε < θ →` (read side by side).
- **Satisfiable.** `theorem sat_half : wellFactorableLevelBounded_obligation (1/2) := wellFactorableLevelBounded_of_le_half le_rfl`, axioms `propext, Classical.choice, Quot.sound`. So the corrected definition is satisfiable: the defect of H's kind (a premise false for every θ) is gone. This says nothing about θ = 29/50, where the statement is open.
- **Same conclusion.** `type_of% (chenCount311_lower_of hold) = type_of% (chenCount311_lower_of_bounded h)` and the same for the Ω forms, both by `rfl`.
- **Axioms** of both new headlines and of `wellFactorableLevel_obligation_false`: the standard three.
- `#check chenCount311_lower_of_bounded`: premise `wellFactorableLevelBounded_obligation (29 / 50)`, conclusion the Brief 110 count at `X^(3/11)` with `K = vConst·2e^γ/1600`.

## The audit (WS3), my pass

I read the definitions of the open hypotheses and the headline premises myself.

- `wellFactorableLevel_obligation`: refuted. Correct.
- `bilinearDistribution_obligation`, `largeSieve_obligation`, `SGDyadic`, `chenL3MissingSpan`: I found no defect of H's kind. The large-sieve constant `N + Q²` is above the Montgomery–Vaughan `N − 1 + Q²`, as the row says; the row admits it cites that from memory. It should be sourced in a later records pass.
- `RestrictionAwareSmallConductorInput`: false at `c ≡ 1`, as the row says; it is a parameterised family and no headline assumes it at a fixed `c`. Correct reading.
- **Correction needed: `typeIICharacterSum_obligation`.** The row says "no refutation found by inspection". But the library already records, in `TypeIIBridge.lean` (Brief 62), that this frozen form misreads the source bracket (`√(MQ)` for `Q√M`) and that "the reviewer's numerical test indicates it is false for every constant". The row should say that: **believed false (Brief 62 numerical test), not refuted in Lean; superseded by `typeIICharacterSumCorrected_obligation`, which is proved**. It is a premise only of `typeIICharacterSum_obligation_implies_corrected`, so nothing live depends on it. For the next brief's T0 or records step.
- `Thm9Statement` checked in Python rather than Lean scratch: a deviation from the spec's wording, acceptable for a finite search, and disclosed.

## Against my expectations

| Prediction | Outcome |
|---|---|
| Refutation theorem, a few lines (~98%) | hit |
| No `refuted` status in tooling (~65%) | hit, recorded in the audit and STATUS |
| One added argument; chain under 300 lines (~80%) | hit, 187 lines |
| Witness at exactly θ = 1/2 (~45%) | better: every θ ≤ 1/2, with the side condition kept so the audit does not read `proved` |
| Another hypothesis refuted (~15%) | no new refutation; but one already believed false and the audit missed the record |
| At least one "no witness" row (~85%) | hit |
| check_records row gate (~85%) | hit |
| No edit to existing .lean beyond AxiomAudit (~95%) | hit (plus the audit-script import bump, which is wiring) |

## Paper v59 (reviewer)

Edited on the device, uncommitted for the next T0; Downloads copy `… 59.docx`; page 24 render-checked; 0 nested sub/sup, 0 em dashes.
- **Hypothesis (WF_θ):** "For every ε with 0 < ε < θ"; X defined explicitly as the sum of 1/log(n + 1) over x ≤ n < 2x, and r(d) as the unweighted count minus X/φ(d) (the builder's wording point); "for all large integers x".
- **Remark:** the hypothesis holds for θ ≤ 1/2 (Siegel–Walfisz), so it is consistent, and Theorem 42 needs it at 29/50; its single-split arbitrary-coefficient form asks for more than well-factorable weights, and the published fixed-class results of that form stop well below x^{29/50} (for instance 29/56, [20, Theorem 8]).
- **§10:** tag brief-112; Theorem 42 now cites `chenCount311_lower_of_bounded` and `_omega`, the obligation `wellFactorableLevelBounded_obligation`, and `wellFactorableLevelBounded_of_le_half`.

v58 was never shared, so the paper does not narrate the defect; `docs/corrections.md` holds that record.
