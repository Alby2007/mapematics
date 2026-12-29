# GT Track: Brief 04

Corollary 2 — the assembly of the mission's headline corollary from its discharged inputs

This is the final brief of the honesty-gap front: not a proof brief in the extraction sense but an **assembly** brief. gt-brief-01 extracted both external dependencies of Corollary 2; gt-brief-02 machine-checked [4]'s second-maximal inequality at odd `q` as `thm9StatementOdd_proved`; gt-brief-03 machine-checked Theorem A part (1) of [5] at `q = 3`, both halves, as `hlmTheoremAQ3Statement_proved`. The paper's own Theorem 1 is machine-checked as `main_sharp` (`Q3/Equality.lean`). Every input Corollary 2 consumes is now machine-checked in exactly the form the proof consumes it; what remains is the corollary itself. The proof text is the paper's own four-line proof of Corollary 2 (`paper/Sharp bound sums of element orders odd order.md`, introduction): the case analysis on the smallest prime divisor, the two numeric comparisons, and the invocation of the three inputs. The honesty frame is unchanged throughout — this brief assembles; it does not re-prove, extend, or generalize anything.

## Step 0. Foundation verification and the gt-brief-03 tag push (own commit if anything must change)

1. `git status` clean. Master is expected to be one commit ahead of `origin/master`: the reviewer's gt-brief-03 paper-update commit (`773de1c`, documentation only — the paper's markdown and regenerated docx). **Push master as the first action**, then verify `git ls-remote origin` agrees.
2. **Push the gt-brief-03 tag**: the review of gt-brief-03 has passed, so `git push origin gt-brief-03` — the workflow's tag-publication step. Confirm it points at `cdfa0e6`.
3. `cd lean && bash PsiQ2/check.sh` — report `CHECK_EXIT`. Nothing should have drifted; if anything did, stop and report.

## T0. Housekeeping (own commits)

Commit `specs/gt-brief-04.md` unchanged. In the same commit, or its own small commits, the two carry-overs from the gt-brief-03 review:

1. **The `set_option maxHeartbeats` remediation.** gt-brief-03 introduced `set_option maxHeartbeats 800000 in` (`General/HLMTheoremAArithmetic.lean`, before `hlm_lemma25_terminal_algebra`) and `set_option maxHeartbeats 1200000 in` (`General/HLMLemma25.lean`, before `hlm_lemma25`) — the first resource overrides anywhere in the library, against the track's uniform no-override convention. Either eliminate both (the honest fix: guide the terminal algebra through intermediate factored steps rather than one large search, exactly as the other certificates of the brief are guided) or — only if elimination genuinely fails — document in each docstring why the declaration structurally needs the hearts it uses, at the tightest value that compiles. Whichever resolution: no new override may be added anywhere in this brief, and the gtbrief03 fingerprint series must verify unchanged piecewise afterward (the overrides are not part of any fingerprint, but the declarations they wrap are — statement and value both frozen — so elimination means re-proving the *same* theorems, not changing them).
2. No other carry-overs: the AxiomAudit inventory is complete as of gt-brief-03.

## Workstream 1. The target registration (own commit)

Register the exact target, additively, in `General/Statements.lean` after `HlmTheoremAQ3Statement`. **The statement text is fixed verbatim** — deviation is a stop-and-report event:

```
def HlmCorollary2Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ 2 ∣ Fintype.card H →
    ((85 / 301 : ℚ) < psiRatio H → Group.IsNilpotent H) ∧
      (¬ Group.IsNilpotent H → psiRatio H = 85 / 301 → IsPrimePrimeExtremalAt 3 7 H)
```

Encoding notes, fixed and not to be re-litigated: the paper's "Let G be a group of odd order" is `¬ 2 ∣ Fintype.card H`; "If ψ′(G) > 85/301, then G is nilpotent" is the first conjunct; "If G is not nilpotent and ψ′(G) = 85/301, then G ≅ (C₇ ⋊ C₃) × C_m with (m, 42) = 1" is the second, with `IsPrimePrimeExtremalAt 3 7 H` encoding exactly that isomorphism class within odd order (the coprimality `m.Coprime (3 * 7)` plus odd order is the paper's `(m, 42) = 1`, and `m = 1` is permitted). The docstring follows the file's idiom: Corollary 2 of the project paper, both halves, assembled from machine-checked inputs; it is not Theorem A part (2), not the `q > 3` material, and not Corollaries B/C of [5].

## Workstream 2. The assembly glue (own commits)

Everything here is elementary; nothing here exists yet. Suggested shapes — the implementer may adjust names but not meanings:

1. **The cyclic-nilpotent conversion**: `IsCyclic H → Group.IsNilpotent H` at the project's universe level. Check first whether mathlib or the project already carries it (`CyclicMaximality` and the abelian-implies-nilpotent mathlib path are the obvious candidates); if it exists, consume it by name and this item collapses. Its contrapositive — `¬ Group.IsNilpotent H → ¬ IsCyclic H` — is what both halves of the assembly consume to enter the inputs' non-cyclicity hypotheses.
2. **The smallest-prime-divisor trichotomy**: for `H` non-cyclic of odd order, `(Fintype.card H).minFac` is an odd prime, hence `= 3` or `≥ 5` — with the cardinality-side facts (`1 < Fintype.card H` from non-cyclicity, `minFac` prime, `minFac ≠ 2` from oddness) packaged once and shared by both conjuncts.
3. **The numeric certificates**: `(679 / 2623 : ℚ) < 85 / 301` — one-line `norm_num`, named in the established style. (`hlmF_five_lt_85_301` : `121/521 < 85/301` and `hlmF_le_121_521` : `5 ≤ r → hlmF r ≤ 121/521` already exist — consume, do not re-prove.)

## Workstream 3. The assembly (own commits)

`hlmCorollary2Statement_proved`, following the paper's proof line by line. The logical skeleton, for both conjuncts at once since the case analysis is shared — the implementer may structure it as one shared case-analysis lemma or duplicate the four lines, whichever is shorter:

1. **Enter non-cyclicity.** For the strict half: argue by contradiction — assume `¬ Group.IsNilpotent H`; the conversion of Workstream 2.1 gives `¬ IsCyclic H`. (Note the strict half genuinely is a contrapositive shape: nilpotence is the conclusion, so the proof assumes its negation and contradicts the strict inequality.) For the equality half the non-nilpotence is a hypothesis directly.
2. **The trichotomy** at `q := (Fintype.card H).minFac`:
   - **`q ≥ 5`**: `thm9StatementOdd_proved` gives `psiRatio H ≤ hlmF q`; `hlmF_le_121_521` descends to `≤ 121/521`; `hlmF_five_lt_85_301` closes `< 85/301` — contradicting the strict hypothesis in the first half and the equality in the second.
   - **`q = 3` and `9 ∣ Fintype.card H`**: `main_sharp` (consuming the non-nilpotence hypothesis — this is exactly where it enters) gives `psiRatio H ≤ 679/2623`; the Workstream-2.3 certificate closes `< 85/301` — same double contradiction.
   - **`q = 3` and `¬ 9 ∣ Fintype.card H`**: `hlmTheoremAQ3Statement_proved`'s inequality half contradicts the strict hypothesis; its equality half **is** the conclusion of the second conjunct — this is the one branch that does not contradict but classifies.
3. **Nothing else.** No new group theory, no re-derivation of any input, no weakening of any hypothesis. If any input's shape turns out not to fit exactly (it should not — the reviewer verified each consumption path before writing this spec), stop and report rather than patching around it.

## Workstream 4. Freeze (own commits)

1. `#print axioms hlmCorollary2Statement_proved` must show exactly `[propext, Classical.choice, Quot.sound]`; add it to `AxiomAudit.lean` in the same pass.
2. **Fingerprint registration**: `lean/PsiQ2/FINGERPRINT_gtbrief04.txt` at the final commit, with its `check.sh` extended-series line. Every previously frozen fingerprint verifies unchanged piecewise — additive only.
3. **Obligation audit**: extend the chain — `Audit/ObligationAuditGt04.lean` importing `ObligationAuditGt03`, headline `hlmCorollary2Statement_proved` concluding `HlmCorollary2Statement` with empty premises; update `scripts/obligation_audit.lean`; regenerate `PsiQ2/OBLIGATIONS_baseline.txt` deliberately and say why in the commit message.
4. **Documentation**: `ARCHITECTURE.md` module map; `docs/gt_dependencies.md` gains a short dated additive status note recording that gt-brief-04 assembled Corollary 2 — the honesty-gap front closed — with the tag reference.
5. Full `check.sh`; report `CHECK_EXIT`.
6. Push master and create tag `gt-brief-04` locally. **Do not push the tag** until the reviewer asks.

## Constraints

- The frozen-statement contract: every declaration in every existing fingerprint file keeps its exact name, type, and value. Add additively. `check.sh` green at every commit; no proof artifacts anywhere outside the unimported Blueprint; standard axioms only; no new `set_option` overrides anywhere.
- **Scope is the assembly and nothing else**: no Theorem A part (2), no `q > 3` material, no Corollaries B/C, no strengthening or restating of any input, no "improvements" to the frozen brief-02/03 declarations however small.
- Line count is not a target, but honest accounting is: this brief is mathematically a four-line proof and its cost should be plumbing — report the true line count and where it went. Estimated size: 200–500 lines including registration, glue, assembly, and documentation overhead. If the shape-mismatch stop-and-report of Workstream 3.3 triggers, that is honest reporting, not failure.
- All documentation updates additive; the extraction document's status notes are dated additions, never edits of the extraction below them.
- Report format as in gt-brief-03: workstream correspondence, deviations with justification, honest accounting, freeze results.
