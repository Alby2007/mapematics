# GT Track: Brief 20

The Fitting length theorem without the five-group list

This is a **proof brief**: it puts `docs/gt_fitting_length_two.md` into Lean. The paper proof has been reviewed and passed. It does not touch the paper. There is one checkpoint, at the end.

Read `AGENTS.md` first.

## Start

Create the local branch `gt-brief-20-work` from `db50a30` (head of `gt-brief-19-work`), with a clean tree. **Nothing is pushed, tagged or merged.** Save this brief as `specs/gt-brief-20.md`.

## Targets

In `namespace PsiQ2`, new files under `lean/PsiQ2/Fitting/`. Adjust binders, casts and universes, not content.

1. Lemma 1: for a finite group G, a **solvable** normal subgroup K and x in G ⧸ K, the orders over the coset x sum to at most `orderOf x * E (Nat.card K) (orderOf x)`, with E as in `sum_le_of_cyclic`.
2. Proposition A:
```lean
theorem isSolvable_of_cyclic_index_le_eleven (H : Type) [Group H] [Finite H]
    (C : Subgroup H) [IsCyclic C] (hC : C.index ≤ 11) : IsSolvable H
```
3. Proposition B:
```lean
theorem exists_surjective_perm_four (G : Type) [Group G] [Finite G] [IsSolvable G]
    (C : Subgroup G) [IsCyclic C] (hC : C.index ≤ 14) (hn : ¬ Metanilpotent G) :
    ∃ f : G →* Equiv.Perm (Fin 4), Function.Surjective f
```
4. The theorem, with no `Classification`:
```lean
theorem metanilpotent_of_lt_psi (G : Type) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) < 301 * psi G) : Metanilpotent G

theorem mulEquiv_perm_four_prod_of_le_psi (G : Type) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) ≤ 301 * psi G) (hn : ¬ Metanilpotent G) :
    ∃ m : ℕ, m.Coprime 6 ∧ Nonempty (G ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod m))
```

Follow the paper proof. Another proof of a step is fine.

**Keep the gt-19 statements as they are.** `metanilpotent_of_psi` and `mulEquiv_perm_four_prod_of_psi` are frozen and stay conditional; add the new theorems beside them. Do not name any declaration `eq_…`: the fingerprint script would skip it. Do not change that script.

## Freeze and verify

As for `gt-brief-19`: import, `AxiomAudit.lean`, `Audit/ObligationAuditGt20.lean` (the new theorems must show **no** premises), `ARCHITECTURE.md`, `docs/INDEX.md`, `FINGERPRINT_gtbrief20.txt` and its `--extended` line in `check.sh`. Update the status line of `docs/gt_fitting_length_two.md`: reviewed, and, only once `check.sh` passes, formalised. Run the full `check.sh` once at the end, then once more in a fresh local clone, and delete the clone.

## Rules

- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `debug.skipKernelTC` or `set_option` overrides, even temporarily in a commit.
- Do not push, tag, merge, rewrite history or delete branches.
- In every file and commit message write "the owner", never an account name, and no project ID.
- Do not edit frozen documents, frozen statements or anything in `paper/`.
- Do not weaken a target or add a hypothesis to it. Do not call the result new.

**Stop and report** if a step is wrong and cannot be repaired without changing a target, or a frozen fingerprint changes.

## Checkpoint (end)

Branch and commits; the statements as typechecked, with `#print axioms`; `git diff --stat db50a30`; both `check.sh` results; any deviation. Then stop.
