# Brief 20: independent scoring results

Reviewer audit of commits `62bbf4d` … `74caf54` (tag `brief-20`, verified on
origin), 2026-12-18. Scored against `holdout/brief-20-expectations.md`.

## Verdict: full pass. The theorem is proved in Lean with no inputs.

```
PsiQ2.main : ∀ (G : Type u_1) [Group G] [Fintype G], ResidualQ2Statement G
'PsiQ2.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Route A was completed: HLM Theorem 3.1 is formalised in full (including the
source's stronger K ≤ X), and so is the classification of odd p-groups with a
cyclic subgroup of index p (the project's own proof, labelled as such).

## Independent rebuild

Fresh checkout of `74caf54`, pinned Lean v4.36.0 / mathlib `fc4f59e` from the
official cache, PsiQ2 compiled from source:

- `lake build PsiQ2 PsiQ2.Blueprint`: success (4684 jobs), no `sorry` warnings.
- `#check @PsiQ2.main` and `#print axioms PsiQ2.main` reproduce the output
  above exactly.
- `#print ResidualQ2Statement` and `#print Thm31Statement`: unchanged.
- `thm31Statement_proved : Thm31Statement`, axioms standard.
- `thm31_trichotomy` (general p prime, any finite G) and
  `pgroup_cyclic_index_p` (odd p; cyclic, C_{p^e} × C_p, or modular with
  b a b⁻¹ = a^(1+p^(e−1)), e ≥ 2) checked by `#check`; statements match the
  source and the standard classification.
- No file other than `Thm31.lean`, `PsiQ2.lean`, `AxiomAudit.lean`,
  `DEPENDENCIES.md`, `check.sh` changed. No forbidden tokens, `set_option`,
  `opaque` or `@[extern]` in any PsiQ2 file.
- `check.sh` change reviewed: the axiom check now parses each audit entry and
  accepts any subset of {propext, Classical.choice, Quot.sound} (some new
  lemmas use fewer axioms), and still rejects any other output. Not weakened.

## Holdout comparison

| Item | Predicted | Result |
|---|---|---|
| A1 split, K ≤ X | done (medium) | done, via `ker_transferSylow_isComplement'` |
| A2 p-group classification | ~40% | **done** (project's own proof) |
| A3/A4 full Thm 3.1 | ~40% | **done** |
| Route B | ~50% taken | not needed |
| `main` closes | ~55% | **done** |

## Failure-mode checklist

| # | Failure mode | Finding |
|---|---|---|
| 1 | statements altered | no (printed) |
| 2 | needed-statement back door | not used |
| 3 | misattribution | p-group classification and Maschke replacement labelled as the project's own |
| 4 | sorry in main / Statement proofs | none |
| 5 | hidden hypotheses on `main` | none (`#check` above) |
| 6 | Route B without explanation | n/a |
| 7 | posting | none reported |

## Literature positioning (reviewer, 2026-12-18)

- HLM 1905.12291 Theorem A covers non-cyclic G of odd order with q exactly
  once; its Corollary C covers non-cyclic G with q^α for every α, but those
  bounds (e.g. 25/61 for q = 3, α = 2) are attained by **nilpotent** groups.
- The Lean theorem is the **non-nilpotent** bound for α ≥ 2 (q = 3): 679/2623,
  attained by C7 ⋊ C9. Searches on 2026-12-18 found no published statement of
  it. This is not proof that it is unknown; the authors are the people to ask.

## Status after Brief 20

- Residual q² theorem (q = 3): machine-checked, no external inputs.
- Formalised along the way: AAI 2009 (strict), HLM 2019 Lemma 2.4, HLM 2019
  (Comm. Algebra) Theorem 3.1, odd p-groups with a cyclic maximal subgroup.
- Not formalised: the q ≥ 5 case of the draft (needs HLM Thm 9; the Lean
  statement is the q = 3 case only), and the equality case.
