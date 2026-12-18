# Math Atlas: Brief 20

**Eliminate `H_Thm31`: the residual q² theorem with no external inputs**

## Objective

Prove, with no theorem arguments and no `sorry`:

```
theorem main (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G
```

Today `main_conditional_v3 : Thm31Statement → ∀ G, ResidualQ2Statement G` is
proved (Brief 19). The only remaining input is HLM Theorem 3.1.

## Conditions (apply to every task)

1. `ResidualQ2Statement` is not changed in any way.
2. No new axioms, no `sorry` outside `Blueprint.lean`, no `native_decide`,
   no `set_option` overrides. `check.sh` must pass.
3. `main_conditional`, `main_conditional_v2`, `main_conditional_v3` and every
   other existing proved declaration stay exactly as they are. New results get
   new names.
4. Every translation between a published statement and its Lean form is
   documented (see "Documentation").

## T0. Housekeeping (first, own commit)

Commit unchanged: `review/independent_scoring/brief-19-scoring-results.md`,
`conjecture/proof_q2_case_draft.md`, `specs/math-atlas-brief-20.md`.

## Source

Theorem 3.1 and its proof are in the open-access copy of HLM, *Sums of element
orders in groups of order 2m with m odd*, Comm. Algebra 47(5) (2019),
2035–2048 (University of Salerno repository, handle 11386/4734155; already
recorded in `docs/thm31_source.md`). The reviewer has read the statement in
that copy. Read the full proof before starting. It uses:

- (S1) Robinson 10.1.9: a cyclic Sylow subgroup for the smallest prime gives
  a normal complement (Burnside). Check mathlib's transfer files first
  (`ker_transferSylow_isComplement'` and neighbours).
- (S2) Gorenstein 5.3.4: the structure of p-groups, p odd, with a cyclic
  subgroup of index p (cyclic, C_{p^(n−1)} × C_p, or the modular group).
  Not in mathlib.
- (S3) Maschke's theorem (in mathlib).

## Route A (preferred): formalise Theorem 3.1 itself

New file `PsiQ2/Thm31.lean`.

- **A1** `thm31_split`: the first part of the theorem, G = P ⋊ K with P the
  Sylow p-subgroup and **K ≤ X** (the source's stronger form), following the
  source's induction on the number of prime divisors.
- **A2** `pgroup_cyclic_index_p`: the p-group classification needed from
  (S2), for odd p. If no openly accessible proof of Gorenstein 5.3.4 can be
  found, you may prove it from first principles; label that proof clearly in
  its docstring and in the proof map as the project's own argument, not as
  Gorenstein's.
- **A3** `thm31_trichotomy`: the full published conclusion (nilpotent, or P
  cyclic, or the case (3) form with K = ⟨y⟩).
- **A4** `thm31Statement_proved : Thm31Statement`, derived from A1 to A3.
- **A5** `main` from `main_conditional_v3` and A4.

## Route B (fallback): prove only what the assembly uses

Use this only if Route A stalls, and say in the report exactly where.

`main_conditional_v3` applies `H_Thm31` only at Step 3, to a group that is
already known to be odd, non-nilpotent, with smallest prime 3, `9 ∣ |G|`,
r the largest prime with r ≥ 5, `679/2623 < psiRatio G`, and an x with
[G:⟨x⟩] = r. With those facts in hand you may be able to avoid the full p-group
classification.

- **B1** State `Thm31NeededStatement` capturing exactly the conclusion the
  Step 3 call site consumes, under exactly the hypotheses available there.
  Prove `thm31Needed_of_thm31 : Thm31Statement → Thm31NeededStatement` (so it
  is visibly no stronger than the published theorem).
- **B2** Prove `main_conditional_v4 : Thm31NeededStatement → ∀ G, ResidualQ2Statement G`
  by reusing the Brief 18/19 assembly.
- **B3** Prove `thm31NeededStatement_proved` by any valid argument, using every
  hypothesis available at the call site (oddness, r ≥ 5, the ratio bound).
  If it uses an argument that is not in the source, document it as the
  project's own.
- **B4** `main` from B2 and B3.

If neither route closes, `sorry` may appear only inside named lemmas in
`Blueprint.lean` (for example, one per missing p-group case), never in `main`
or in any `…Statement` proof, and the report must list exactly which lemmas
remain.

## Documentation

- `docs/thm31_proof_map.md`: one row per step of the source proof (or of the
  Route B argument), with the Lean declaration, whether it follows the source
  or is the project's own argument, and every repackaging.
- Update `docs/thm31_source.md` with a table of every translation between the
  published statement and the Lean statements used (`Thm31Statement`, and
  `Thm31NeededStatement` if Route B is used): names, conjugation orientation,
  internal encoding of semidirect and direct products, K ≤ X versus cyclic
  complement, universe packaging.
- Update `DEPENDENCIES.md`: if `main` closes, no row may be `hypothesis`.

## Out of scope

The equality case (G ≅ (C7 ⋊ C9) × C_m). Any mathlib PR.

## Report

T0 commit; route taken; status of every A or B item; full axiom audit
including `main`; the output of `#check @PsiQ2.main` and
`#print axioms PsiQ2.main`; commit hashes; tag `brief-20` on the final pushed
commit.

## Rules (unchanged)

- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
