# Brief 21: independent scoring results

Reviewer audit of commits `6c907ab` … `e7d137e` (tag `brief-21`, verified on
origin; `brief-20` still at `74caf54`; history linear), 2026-12-19. Scored
against `holdout/brief-21-expectations.md`.

## Verdict: full pass. The equality case is a theorem, machine-checked.

## Independent rebuild

Fresh checkout of `e7d137e`, pinned Lean v4.36.0 / mathlib `fc4f59e`:

- `lake build PsiQ2 PsiQ2.Blueprint`: success (4692 jobs).
- `#check` reproduces `equality_iff` and `main_sharp` exactly as reported:
  hypotheses are only odd order, minFac = 3, 9 ∣ |G|, not nilpotent.
- `#print IsExtremal63`: ∃ m, 0 < m ∧ m.Coprime 63 ∧ Nonempty (G ≃* G63 × Multiplicative (ZMod m)).
  Not loose: coprimality and m > 0 present, and the iso is a genuine
  `MulEquiv`.
- `G63 := C7 ⋊[c9Action] C9`, with `c7AutTwo_apply : c7AutTwo x = x ^ 2` by
  `rfl`; `card_G63 = 63`, `not_nilpotent_G63`, `psiRatio_G63 = 679/2623`,
  `psiRatio_G63_prod` (any m > 0 coprime to 63) all proved.
- `#print axioms main_sharp`, `psiRatio_G63_prod`: standard three only.
- `ResidualQ2Statement` and `main` unchanged; `Main.lean`, `Defs.lean`,
  `Thm31.lean`, `Assembly.lean`, `AAI.lean` untouched.
- No `sorry`, `axiom`, `native_decide`, `set_option`, `opaque` or `@[extern]`
  outside Blueprint. Two stale probe files from Brief 11 deleted (fine).

## Holdout comparison

| Item | Predicted | Result |
|---|---|---|
| E1, E2 | done | done |
| E3 uniqueness | done (medium) | done, plus a cyclic-transport variant |
| E4 | done | done |
| ⇐ | done | done |
| ⇒ | ~60% | **done** (`z_bound_eq` ~230 lines, `step4b_extremal` ~250) |
| T3 paper | iff T2 | done, Conjecture 3 → Theorem 3 |
| T4 | no B(q) violation for q = 3, 5, 7 | none; equality groups exactly (C_p ⋊ C_{q²}) × C_m |

## Failure-mode checklist

| # | Failure mode | Finding |
|---|---|---|
| 1 | loose IsExtremal63 | no |
| 2 | wrong action / ψ asserted | no; x ↦ x², kernel 3 proved, ψ computed |
| 3 | extra hypotheses | no |
| 4 | main edited | no |
| 5 | paper edited beyond scope | no; .docx untouched |
| 6 | T4 as theorem | no; reported as data |

## T4 data (q = 5, 7)

Equality groups: C11 ⋊ C25 and C7 × (C11 ⋊ C25) for q = 5; C29 ⋊ C49 for
q = 7. Near-misses are the expected configurations (C11 ⋊ C125, C31 ⋊ C25,
C41 ⋊ C25, C7 × (C29 ⋊ C7)). Consistent with B(q) for q ≤ 7; the reviewer's
calculation predicts B(q) fails from q = 17 (Sophie Germain switching), which
is out of data range.

## Reviewer edits to the paper after this brief

- Abstract now states the equality characterisation.
- Section 5 Lean block shows `main_sharp` with its hypotheses instead of
  omitting them.
- Proof of Theorem 3, (4a): rewrote a nested-subscript expression as
  G63 × (C_{m′} × P) ≅ G63 × C_m, m = m′r^a.
- Section 7: "the proofs of Theorems 1 and 3 are machine-checked".
- .docx regenerated from the Markdown.
