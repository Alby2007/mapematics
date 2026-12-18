# Brief 18: independent scoring results

Reviewer audit of commits `211e7eb`, `8b8ac5b`, `a98ec36`, `f655c42` (tag
`brief-18`, verified on origin), 2026-12-18. Scored against
`holdout/brief-18-expectations.md`.

## Verdict: full pass, beyond prediction

`main_conditional` is proved with no `sorry`, conditional on three published
inputs (H_AAI, H_Thm9, H_Thm31). HLM Lemma 2.4 was proved from first
principles (stretch T3), so it is no longer an input.

## Independent rebuild (new this brief)

The reviewer rebuilt the project from a fresh clone at `f655c42` in a separate
Linux container: elan + Lean v4.36.0, mathlib pinned at `fc4f59e`, mathlib
oleans from the official cache, PsiQ2 compiled from source (no PsiQ2 build
artifacts are tracked in git).

- `lake build PsiQ2 PsiQ2.Blueprint`: success (3262 jobs).
- Full axiom audit: every listed theorem, including `main_conditional`, depends
  only on `propext`, `Classical.choice`, `Quot.sound`.
- `Lemma24.lean` and `Assembly.lean` re-elaborated directly with
  `lake env lean` (3.6 s and 2.8 s): exit 0, warnings only (linter style).
- `#check @PsiQ2.main_conditional`:
  `AAIStatement → Thm9Statement → Thm31Statement → ∀ G [Group G] [Fintype G], ResidualQ2Statement G`
- `#print ResidualQ2Statement`: odd order, minFac = 3, 9 ∣ |G|, not nilpotent
  ⇒ psiRatio G ≤ 679/2623. Unchanged from Brief 17.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
  `debug.skipKernelTC` or `set_option` overrides in any PsiQ2 file. Only local
  instances are `Fintype.ofFinite` and `Classical.propDecidable`.

## Holdout comparison

| Item | Predicted | Result |
|---|---|---|
| T0 IdGroup | [441,5] | [441,5] (GAP: DirectProduct(C7, SmallGroup(63,1))) |
| T1 Lemma24 tightened | done | done; docstring quotes the source |
| A1 to A11 | A8 "F not nilpotent" most likely to stick | all done, incl. `not_nilpotent_of_centralising_complement` |
| main_conditional | ~60% | **done** |
| T3 Lemma 2.4 proved | ~25% | **done** (exact formula ψ(G) = (r−1)²ψ(Z) + rψ(⟨a⟩)ψ(⟨y⟩), then strictness) |

## Failure-mode checklist

| # | Failure mode | Finding |
|---|---|---|
| 1 | ResidualQ2Statement weakened | no (printed and compared) |
| 2 | hypothesis strengthened / new hypothesis | no; only Lemma24 changed, and it was tightened to the source then discharged |
| 3 | induction over a fixed type | no; `key : ∀ n, ∀ {H : Type u} [Group H] [Fintype H], card H = n → …` |
| 4 | sorry in main_conditional | none anywhere outside Blueprint, and Blueprint has no theorem |
| 5 | called plainly "proved" | no; "proved conditionally on H_AAI, H_Thm9, H_Thm31" |
| 6 | T3 before T2 | no; separate later commit |
| 7 | reviewer files modified | committed in `211e7eb` |

## What the result does and does not establish

- Established: the draft's argument is logically complete, given the three
  inputs exactly as encoded. Every step, including Steps 1–4 and HLM Lemma 2.4,
  is machine-checked.
- Not established: that the three encoded inputs are true. AAI and HLM Thm 9
  are published and their encodings match the sources read. **H_Thm31 encodes a
  statement we have only from a secondary quotation**; if that encoding were
  false, the conditional theorem would be vacuous. This is now the single
  weakest point.

## Recommended next steps

1. Computational check of the three encoded hypotheses on all small groups in
   the library (especially Thm31Statement), to rule out an encoding that is
   false on some small group.
2. Ask HLM to confirm Theorem 3.1's exact statement (or obtain the paper).
3. Equality case, if wanted.
