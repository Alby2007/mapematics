# Spec: mathlib PR — generalise `Ideal.Quotient.maximal_of_isField` to noncommutative rings

Status: draft, not yet submitted. Do not open the PR without explicit instruction.
Date written: 2026-12-17. Verified against mathlib master on that date.

## 1. Summary

`Ideal.Quotient.maximal_of_isField` in `Mathlib.RingTheory.Ideal.Quotient.Basic` is stated
for `[CommRing R]`, but its conclusion follows from strictly weaker hypotheses:
`[Ring R]` with `[I.IsTwoSided]`. The forward direction of this correspondence
(`Quotient.divisionRing`: maximal two-sided ideal implies division-ring quotient) is
already noncommutative in mathlib; only the converse is stuck at `CommRing`. This is an
asymmetry in the basic ideal/quotient API. The generalised proof exists and is
machine-checked (see provenance). Expected downstream breakage: minimal, because
`I.IsTwoSided` synthesises automatically in commutative contexts.

## 2. Provenance and evidence

- Discovered by the controlled generalisation experiment of Brief 11 in this repository
  (position 13 of the frozen order, outcome `generalisation_proved`).
- Machine-checked proof: `lean/generalise_v3/agent/pos013.lean` (compiles against the
  pinned mathlib with no `sorry`).
- Absence verified per the absence-claim protocol, claim A3-011 in
  `data/absence_claims.jsonl`: the pinned version is inside a commutative binder, and
  current master was re-fetched on 2026-12-17 — still `[CommRing R]` at
  `Mathlib/RingTheory/Ideal/Quotient/Basic.lean`.
- Methodological caveat, disclosed for completeness: the proof was produced in an
  experiment window that overran its nominal cap (documented in `docs/findings-11.md`);
  this affects the experiment's effort statistics, not the proof's validity, which is
  kernel-checked.

## 3. Current state of mathlib

File: `Mathlib/RingTheory/Ideal/Quotient/Basic.lean`. Section variables are
`variable {ι ι' R : Type*} [Ring R] (I J : Ideal R) {a b : R}` — the file is already
ring-general at section level, and commutative results carry their own binders.

Relevant current declarations:

```lean
-- already noncommutative: maximal (as a left ideal) two-sided I implies division-ring quotient
protected noncomputable abbrev divisionRing [I.IsMaximal] : DivisionRing (R ⧸ I)

-- commutative only — the target of this PR
theorem maximal_of_isField {R} [CommRing R] (I : Ideal R) (hqf : IsField (R ⧸ I)) :
    I.IsMaximal

-- commutative only — stays commutative, see section 5
theorem maximal_ideal_iff_isField_quotient {R} [CommRing R] (I : Ideal R) :
    I.IsMaximal ↔ IsField (R ⧸ I)
```

Note on semantics: for noncommutative `R`, mathlib's `Ideal R` is a left ideal
(a `Submodule R R`); `[I.IsTwoSided]` adds right-multiplication closure, and
`I.IsMaximal` means maximal among left ideals. Mathlib's own docstring for
`Quotient.divisionRing` already uses exactly this reading ("maximal as a left ideal"),
so the generalised converse uses the same established semantics.

## 4. Proposed change

### 4a. In-place generalisation (the PR's core)

Replace the binder `[CommRing R]` with `[Ring R] [I.IsTwoSided]` and repair the proof.
The exact machine-checked code (compiled against the pin; elaborated cleanly when
probed standalone on 2026-12-17):

```lean
/-- If the quotient by an ideal is a field, then the ideal is maximal. -/
theorem maximal_of_isField {R} [Ring R] (I : Ideal R) [I.IsTwoSided] (hqf : IsField (R ⧸ I)) :
    I.IsMaximal := by
  apply Ideal.isMaximal_iff.2
  constructor
  · intro h
    rcases hqf.exists_pair_ne with ⟨⟨x⟩, ⟨y⟩, hxy⟩
    exact hxy (Ideal.Quotient.eq.2 (mul_one (x - y) ▸ I.mul_mem_left _ h))
  · intro J x hIJ hxnI hxJ
    rcases hqf.mul_inv_cancel (mt Ideal.Quotient.eq_zero_iff_mem.1 hxnI) with ⟨⟨y⟩, hy⟩
    have hyx : Ideal.Quotient.mk I (y * x) = 1 := by
      rw [map_mul, hqf.mul_comm, ← map_mul]
      exact hy
    rw [← zero_add (1 : R), ← sub_self (y * x), sub_add]
    exact J.sub_mem (J.mul_mem_left _ hxJ) (hIJ (Ideal.Quotient.eq.1 hyx))
```

The diff against the original proof is exactly the repair:

- original: uses `x * y` and `J.mul_mem_right _ hxJ` — the inverse acts on the right,
  and right-multiplication closure of the comparison ideal is used;
- generalised: introduces `hyx` flipping the inverse to the left via `hqf.mul_comm`
  (commutativity of the *quotient*, which `IsField` supplies as a mixin), then uses
  `y * x` and `J.mul_mem_left _ hxJ` — only left-ideal structure is needed.

Why the repair is necessary: in the noncommutative setting `Ideal R` and the
comparison ideal `J` are left ideals, so membership transfer into `J` must multiply
on the left. The field inverse from `mul_inv_cancel` is on the right (`x * y = 1`),
so without commutativity of the quotient the proof cannot close. `IsField` is a
Prop-valued mixin, so `hqf.mul_comm` is available regardless of `R`'s commutativity —
that is precisely what makes the generalisation true.

### 4b. What is deliberately NOT in scope

**No division-ring companion theorem.** A natural-looking strengthening —
"`DivisionRing (R ⧸ I)` implies `I.IsMaximal`" — was considered, probe-written and
rejected, for two reasons documented here so a reviewer's suggestion can be answered:

1. It is not coherently statable in mathlib idiom. A `[DivisionRing (R ⧸ I)]` instance
   hypothesis posits operations on the quotient type that need not agree with the
   quotient ring structure derived from `I`; nothing in the statement forces them to
   coincide. `IsField` avoids this by being a Prop-valued mixin over the existing
   ring structure. Mathlib has no `IsDivisionRing` mixin (verified 2026-12-17: zero
   hits in the library), so no Prop-only formulation exists.
2. The probe confirmed the incoherence concretely: `inv_mul_cancel₀` fails to apply
   because the zero of the arbitrary instance does not unify with the quotient zero.

If a reviewer wants the division-ring converse, the correct upstream path is a
separate PR adding an `IsDivisionRing` mixin (nontrivial + two-sided inverses), after
which the converse is a short proof using `inv_mul_cancel` in place of the
`mul_comm` flip. Out of scope here.

**`maximal_ideal_iff_isField_quotient` stays commutative — necessarily, not lazily.**
In the noncommutative setting the forward direction fails for `IsField`: a maximal
ideal's quotient is a division ring, not necessarily commutative. Counterexample:
`R = ℍ` (quaternions over `ℝ`), `I = ⊥`. Every nonzero left ideal of a division ring
contains a unit, so `⊥` is maximal among left ideals; but `ℍ ⧸ ⊥ ≅ ℍ` is not
commutative, so `IsField (ℍ ⧸ ⊥)` is false. The iff cannot survive generalisation
with `IsField` on the right-hand side.

## 5. Breakage analysis

The signature change is backward-compatible in commutative contexts because of:

```lean
-- Mathlib/RingTheory/Ideal/Defs.lean:112 (pin; re-verify on master)
instance {α} [CommRing α] (I : Ideal α) : I.IsTwoSided := inferInstance
```

Downstream uses of `maximal_of_isField` in the pin (re-verify on master at PR time):
exactly one use each in `RingTheory/Artinian/Module.lean`, `RingTheory/Frobenius.lean`,
`RingTheory/Ideal/GoingUp.lean`, `RingTheory/Ideal/Int.lean`,
`RingTheory/Ideal/Quotient/HasFiniteQuotients/Basic.lean`. All five are in commutative
contexts, so the `IsTwoSided` instance synthesises and no use site should need changes.
`maximal_ideal_iff_isField_quotient` applies the theorem in its reverse direction and
is itself commutative, so it is unaffected.

Risk of new breakage outside these files: low but nonzero — any proof that applies
`maximal_of_isField` with a metavariable ring could now leave an `IsTwoSided` instance
goal. A full mathlib build is the only real check; budget for it.

## 6. Verification checklist before submission

1. Re-fetch master `Mathlib/RingTheory/Ideal/Quotient/Basic.lean` and confirm the
   theorem is still commutative and still shaped as expected. (If someone has upstreamed
   this in the meantime, close this spec.)
2. Apply the change on a current mathlib checkout; build the module.
3. Build the five downstream files listed above plus `archive`/`counterexamples` hits
   if any appear in a fresh grep.
4. Full `lake build` of mathlib — required for any PR touching a core file.
5. Style: mathlib requires two-space indentation, docstrings on theorems (present),
   no lines over 100 chars; run the style lint script. Check whether the binder ordering
   `(I : Ideal R) [I.IsTwoSided]` matches prevailing style for instance-implication
   theorems in this module (it does in the pin — e.g. `modulePi`).
6. Grep the diff for accidental changes — the diff should touch exactly one theorem.

## 7. PR logistics (when instructed)

- Suggested title: `feat(RingTheory/Ideal): generalise Quotient.maximal_of_isField to noncommutative rings`
- Suggested description:

  > `maximal_of_isField` was stated for `[CommRing R]`, but the proof only needs
  > commutativity of the quotient, which `IsField` already supplies as a mixin.
  > Generalised to `[Ring R]` with `[I.IsTwoSided]`, matching the existing
  > noncommutative forward direction `Quotient.divisionRing`. The inverse must act on
  > the left because ideals are left ideals in the noncommutative setting; the
  > quotient's commutativity (`hqf.mul_comm`) performs the flip. No downstream changes
  > needed: ideals in commutative rings are automatically two-sided.

- Do not mention this repository's experiment unless asked; mathlib review cares about
  the mathematics. If asked about motivation: two-sided-ideal machinery exists in
  mathlib but the basic correspondence theorems lag behind it; this closes one gap.
- The author of record must be a human with a GitHub account who has read the diff;
  per project policy this PR is not to be opened by an automated process.

## 8. Open questions

- Should `I.IsTwoSided` be a section-level variable instead of a per-theorem binder?
  Current module style uses per-declaration binders; follow it.
- Naming: the theorem name is unchanged — the generalisation is strictly broader in
  scope but identical in mathematical content for commutative users, so no rename is
  warranted.
- If mathlib later adds an `IsDivisionRing` mixin, this theorem gains a companion
  almost for free; watch for it.
