# GT Track: Brief 19

psi'(G) > 67/301 forces Fitting length at most two

This is a **proof brief**: it moves existing Lean into the repository and finishes it. It does not touch the paper. There are two checkpoints.

Read `AGENTS.md` first, especially *No proof artifacts, ever*, *Frozen means frozen*, *Honesty framing* and *Git discipline*.

## Start

Create the local branch `gt-brief-19-work` from local `master` and record the starting hash. The tree must be clean. **Nothing is pushed, tagged or merged.** Save this brief as `specs/gt-brief-19.md`.

Sources, in the project's private files: `theorem-D.md`, `Metanilpotent.lean`, `PsiFit.lean`, and the internal review `review.md`. The Lean was written for Lean 4.33 and has not been built by the reviewer.

## Workstream 1: port

Move the two files to `lean/PsiQ2/Fitting/`, namespace `PsiQ2`, on the repository's toolchain. Reuse `PsiQ2.psi`, `PsiQ2.psiC` and `PsiQ2.psiRatio` and existing lemmas in place of the duplicates, if the definitions agree. Keep:

```lean
def Metanilpotent (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, ∃ _ : N.Normal, Group.IsNilpotent N ∧ Group.IsNilpotent (G ⧸ N)
```

and `Classification` (the five order spectra), as a named hypothesis, and

```lean
theorem metanilpotent_of_psi (hC : Classification) (G : Type) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) < 301 * psi G) : Metanilpotent G
```

Remove the `set_option maxHeartbeats` if you can do so by splitting `finite_check`; if not, say so in the report.

## Workstream 2: sharpness and equality

```lean
theorem not_metanilpotent_perm_four_prod (m : ℕ) (hm : m.Coprime 6) :
    ¬ Metanilpotent (Equiv.Perm (Fin 4) × Multiplicative (ZMod m))

theorem psi_perm_four_prod (m : ℕ) [NeZero m] (hm : m.Coprime 6) :
    301 * psi (Equiv.Perm (Fin 4) × Multiplicative (ZMod m)) = 67 * psiC (24 * m)

theorem eq_perm_four_prod_of_psi (hC : Classification) (G : Type) [Group G] [Fintype G]
    (hG : 301 * psi G = 67 * psiC (Fintype.card G)) (hn : ¬ Metanilpotent G) :
    ∃ m : ℕ, m.Coprime 6 ∧ Nonempty (G ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod m))
```

Adjust binders and instances freely, not content. Argument for the third (strong induction on |G|):
- The element of large order and i ≤ 14 follow as before, since psi(C_n) > n²∏p/(p+1) strictly for n > 1.
- If the largest prime P exceeds i: with S the Sylow subgroup, psi'(G/S) ≥ psi'(G) and G/S is not metanilpotent, so by the theorem psi'(G/S) = 67/301 and by induction G/S ≅ S4 × C_m. Equality in Lemma 2 forces conjugation on S to be trivial on every coset, because |S| < psi(S). So S is central and, the orders being coprime, G ≅ S × G/S.
- Otherwise, with K the core and H = G/K: only H = S4 with |K| prime to 6 reaches the bound, so every case inequality other than that one must be proved strict. Equality in Lemma 2 then forces K central, and G ≅ S4 × K.

The orders of G in the two cases make m coprime to 6.

**Checkpoint A.** Report the statements as typechecked, `#print axioms`, the commits and any deviation. Then continue with Workstream 3 without waiting.

## Workstream 3: the five-group list, on paper first

The aim is to prove `Classification`: a finite H with a cyclic core-free subgroup of index at most 14, not metanilpotent, has one of the five order spectra. **Do not formalise yet.** Write a paper proof, or a plan with each step marked proved or open, in `docs/` on the branch. A proof may use a different intermediate statement, as long as it gives the bound in the main theorem. `native_decide`, a new axiom or output from GAP are not proofs. If no route looks feasible in Lean, say so and why; `Classification` then stays a named hypothesis.

**Checkpoint B.** Report the paper proof or the obstruction, and stop. It is reviewed before any Lean.

## Verify

At Checkpoint A, follow the pattern of `gt-brief-18`: import in `PsiQ2.lean`, endpoints in `AxiomAudit.lean`, the obligation audit (where `Classification` must show as a premise), `ARCHITECTURE.md` (saying it is conditional), a fingerprint file and its line in `check.sh`. Run the full `check.sh` once.

## Rules

- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `debug.skipKernelTC`, even temporarily in a commit.
- Do not push, tag, merge, rewrite history or delete branches.
- In every file and commit message write "the owner", never an account name, and no project ID.
- Do not edit frozen documents, frozen statements or anything in `paper/`.
- Do not weaken a target or add a hypothesis beyond those shown. Do not call the result new, and do not call it proved without naming `Classification`.

**Stop and report** if a step is wrong and cannot be repaired without changing a target, or a frozen fingerprint changes.
