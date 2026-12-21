/-
Copyright (c) 2026 Albert Jemmett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Albert Jemmett
-/
import PsiQ2.SophieGermain.LowerBound.CharacterObligations

/-!
# The conductor reorganization (Brief 52, Workstream 4)

**This file is finite combinatorics about Dirichlet characters — bookkeeping,
not analysis.** It proves the primitive/imprimitive reorganization of the sum
over all characters of all moduli up to `Q`: every character is the induction
(`changeLevel`) of a unique primitive character of its conductor. It proves
nothing about primes, touches no distribution estimate, and is not consumed by
the character large sieve of `CharacterTransfer.lean`; it is inventory for the
coprime-form large sieve's imprimitive-character handling in a later brief.

The mathematical content is entirely in mathlib already
(`conductor_changeLevel` — the invariance of the conductor under induction —
plus `changeLevel_primitiveCharacter`, `primitiveCharacter_isPrimitive`,
`changeLevel_injective`, `conductor_dvd_level`); what is added here is the
finset bookkeeping that turns those facts into the sum identity.

## Contents

1. `sum_characters_eq_primitive_sources` — the per-modulus bijection form:
   the sum over all characters mod `n` equals the sum over primitive pairs
   `(d, χ₀)` with `d ∣ n` of the induced characters.
2. `conductorReorganization_holds` — the frozen obligation of Brief 51, as a
   theorem.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

open Finset DirichletCharacter ZMod

namespace PsiQ2

/-- **The per-modulus primitive-source bijection.** The sum of `F` over all
Dirichlet characters mod `n` equals the sum over divisors `d` of `n` and
primitive characters mod `d` of `F` at the induced character — the standard
correspondence, with uniqueness coming from the invariance of the conductor
under `changeLevel` (mathlib's `conductor_changeLevel`). The `if`-form carries
the divisibility evidence exactly as the frozen obligation does. -/
theorem sum_characters_eq_primitive_sources (n : ℕ) [NeZero n]
    (F : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ) :
    ∑ χ : DirichletCharacter ℂ n, F χ =
      ∑ x ∈ n.divisors.sigma (fun d =>
          (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            (fun χ₀ => χ₀.IsPrimitive)),
        if h : x.1 ∣ n then F (changeLevel h x.2) else 0 := by
  classical
  set Pairs := n.divisors.sigma (fun d =>
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ₀ => χ₀.IsPrimitive)) with hPairs
  -- the divisibility witness extracted from membership
  have dvd_of_mem : ∀ p ∈ Pairs, p.1 ∣ n := by
    intro p hp
    rw [hPairs, Finset.mem_sigma] at hp
    exact (Nat.mem_divisors.mp hp.1).1
  symm
  refine Finset.sum_bij (fun p hp => changeLevel (dvd_of_mem p hp) p.2) ?_ ?_ ?_ ?_
  · -- forward map lands in the univ of characters mod n
    intro p _
    exact Finset.mem_univ _
  · -- injectivity: equal induced characters have equal conductors, hence
    -- equal source moduli; then changeLevel_injective finishes
    intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨d₁, χ₁⟩
    rcases p₂ with ⟨d₂, χ₂⟩
    have hp₁' := hp₁
    have hp₂' := hp₂
    rw [hPairs, Finset.mem_sigma] at hp₁' hp₂'
    have hprim₁ : χ₁.IsPrimitive := (Finset.mem_filter.mp hp₁'.2).2
    have hprim₂ : χ₂.IsPrimitive := (Finset.mem_filter.mp hp₂'.2).2
    have hcond : d₁ = d₂ := by
      have e1 : (changeLevel (dvd_of_mem ⟨d₁, χ₁⟩ hp₁) χ₁).conductor = d₁ := by
        rw [DirichletCharacter.conductor_changeLevel]
        exact (DirichletCharacter.isPrimitive_def χ₁).mp hprim₁
      have e2 : (changeLevel (dvd_of_mem ⟨d₂, χ₂⟩ hp₂) χ₂).conductor = d₂ := by
        rw [DirichletCharacter.conductor_changeLevel]
        exact (DirichletCharacter.isPrimitive_def χ₂).mp hprim₂
      rw [← e1, ← e2, heq]
    subst hcond
    have hχ : χ₁ = χ₂ := by
      have hinj := DirichletCharacter.changeLevel_injective
        (R := ℂ) (dvd_of_mem ⟨d₁, χ₁⟩ hp₁)
      apply hinj
      show changeLevel (dvd_of_mem ⟨d₁, χ₁⟩ hp₁) χ₁ =
        changeLevel (dvd_of_mem ⟨d₁, χ₁⟩ hp₁) χ₂
      have align : changeLevel (dvd_of_mem ⟨d₁, χ₂⟩ hp₂) χ₂ =
          changeLevel (dvd_of_mem ⟨d₁, χ₁⟩ hp₁) χ₂ := rfl
      rw [← align]
      exact heq
    rw [hχ]
  · -- surjectivity: every character is the induction of its own primitive
    -- character of its conductor
    intro χ _
    have hmem : (⟨χ.conductor, χ.primitiveCharacter⟩ :
        Σ d, DirichletCharacter ℂ d) ∈ Pairs := by
      rw [hPairs, Finset.mem_sigma]
      refine ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne n⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
    refine ⟨⟨χ.conductor, χ.primitiveCharacter⟩, hmem, ?_⟩
    show changeLevel (dvd_of_mem _ hmem) χ.primitiveCharacter = χ
    have align : changeLevel (dvd_of_mem _ hmem) χ.primitiveCharacter =
        changeLevel χ.conductor_dvd_level χ.primitiveCharacter := rfl
    rw [align]
    exact χ.changeLevel_primitiveCharacter
  · -- function agreement: the if-form collapses at the true branch
    intro p hp
    rw [dite_eq_left (dvd_of_mem p hp)]

/-- The divisor finset as a filtered interval — the bridge used to reindex the
induction increment. -/
theorem divisors_eq_filter_Icc (m : ℕ) (hm : 1 ≤ m) :
    m.divisors = (Finset.Icc 1 m).filter (fun d => d ∣ m) := by
  ext d
  rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨hd, _⟩
    have hpos : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos hd (by omega))
    exact ⟨⟨hpos, Nat.le_of_dvd (by omega) hd⟩, hd⟩
  · intro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, by omega⟩

/-- **The frozen obligation, for all `Q`** — proved by induction on `Q`; the
increment at `Q+1` is exactly the per-modulus primitive-source bijection.
This is the auxiliary quantified form; the frozen statement follows at `1 ≤ Q`. -/
theorem conductorReorganization_allQ (F : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ) :
    ∀ Q : ℕ,
    ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, F χ
      = ∑ d ∈ Finset.Icc 1 Q,
        ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ₀ => χ₀.IsPrimitive),
          (∑ q ∈ Finset.Icc 1 Q,
            if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0) := by
  intro Q
  induction Q with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬1 ≤ 0)]
    simp
  | succ Q ih =>
    classical
    -- abbreviations for the primitive-character finsets
    set prim : ∀ d : ℕ, Finset (DirichletCharacter ℂ d) := fun d =>
      (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χ₀ => χ₀.IsPrimitive) with hprimdef
    -- step 1: split the outer d-sum of the RHS at Q+1
    have hOuter : ∑ d ∈ Finset.Icc 1 (Q + 1),
          ∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 (Q + 1),
            if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)
        = (∑ d ∈ Finset.Icc 1 Q,
            ∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 (Q + 1),
              if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)) +
          ∑ χ₀ ∈ prim (Q + 1), (∑ q ∈ Finset.Icc 1 (Q + 1),
            if h : (Q + 1) ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1) _
    -- step 2: in the rows d ≤ Q, split each inner q-sum at Q+1
    have hInner : ∀ d ∈ Finset.Icc 1 Q,
        (∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 (Q + 1),
          if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0))
        = (∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 Q,
            if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)) +
          ∑ χ₀ ∈ prim d,
            if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0 := by
      intro d _
      calc (∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 (Q + 1),
            if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0))
          = ∑ χ₀ ∈ prim d, ((∑ q ∈ Finset.Icc 1 Q,
              if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0) +
            (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)) :=
          Finset.sum_congr rfl (fun χ₀ _ =>
            Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1) _)
        _ = (∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 Q,
              if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)) +
            ∑ χ₀ ∈ prim d,
              if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0 :=
          Finset.sum_add_distrib
    -- step 3: the new row d = Q+1 collapses to the primitive characters themselves
    have hNewRow : ∑ χ₀ ∈ prim (Q + 1), (∑ q ∈ Finset.Icc 1 (Q + 1),
          if h : (Q + 1) ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)
        = ∑ χ₀ ∈ prim (Q + 1), F χ₀ := by
      refine Finset.sum_congr rfl (fun χ₀ _ => ?_)
      rw [Finset.sum_eq_single (Q + 1) _ _]
      · rw [dite_eq_left (dvd_refl (Q + 1)), DirichletCharacter.changeLevel_self]
      · intro q hq hqne
        rw [Finset.mem_Icc] at hq
        have hndvd : ¬ (Q + 1) ∣ q := by
          intro hdvd
          have hle : Q + 1 ≤ q := Nat.le_of_dvd (by omega) hdvd
          omega
        rw [dite_eq_right hndvd]
      · simp
    -- step 4: the increment, unified over the divisor finset of Q+1
    have hq1 : 1 ≤ Q + 1 := by omega
    -- the per-modulus bijection at Q+1, de-sigmatized
    have hperq : ∑ χ : DirichletCharacter ℂ (Q + 1), F χ =
        ∑ d ∈ (Q + 1).divisors, ∑ χ₀ ∈ prim d,
          (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0) := by
      rw [sum_characters_eq_primitive_sources (Q + 1) F]
      exact (Finset.sum_sigma' (Q + 1).divisors prim
        (fun d χ₀ => if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)).symm
    -- the divisor sum splits at Q+1 into the increment pieces
    have hdivsplit : ∑ d ∈ (Q + 1).divisors, ∑ χ₀ ∈ prim d,
          (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)
        = (∑ d ∈ Finset.Icc 1 Q, ∑ χ₀ ∈ prim d,
            (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)) +
          ∑ χ₀ ∈ prim (Q + 1), F χ₀ := by
      -- non-divisor rows vanish, so the divisors-filter may be dropped
      have hvanish : ∀ d ∈ Finset.Icc 1 (Q + 1),
          d ∉ (Finset.Icc 1 (Q + 1)).filter (fun d => d ∣ (Q + 1)) →
          (∑ χ₀ ∈ prim d,
            (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)) = 0 := by
        intro d hd hdnot
        rw [Finset.mem_filter, not_and] at hdnot
        have hnd : ¬ d ∣ (Q + 1) := hdnot hd
        refine Finset.sum_eq_zero (fun χ₀ _ => ?_)
        rw [dite_eq_right hnd]
      rw [divisors_eq_filter_Icc (Q + 1) hq1,
        Finset.sum_subset (Finset.filter_subset _ _) hvanish]
      -- split the full interval at the top
      have hsplit : ∑ d ∈ Finset.Icc 1 (Q + 1), ∑ χ₀ ∈ prim d,
            (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)
          = (∑ d ∈ Finset.Icc 1 Q, ∑ χ₀ ∈ prim d,
              (if h : d ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0)) +
            ∑ χ₀ ∈ prim (Q + 1),
              (if h : (Q + 1) ∣ (Q + 1) then F (DirichletCharacter.changeLevel h χ₀) else 0) :=
        Finset.sum_Icc_succ_top hq1 _
      rw [hsplit]
      refine congrArg _ ?_
      refine Finset.sum_congr rfl (fun χ₀ _ => ?_)
      rw [dite_eq_left (dvd_refl (Q + 1)), DirichletCharacter.changeLevel_self]
    -- assemble: RHS(Q+1) = RHS(Q) + increment = RHS(Q) + layer
    have hRHS : ∑ d ∈ Finset.Icc 1 (Q + 1),
          ∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 (Q + 1),
            if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)
        = (∑ d ∈ Finset.Icc 1 Q,
            ∑ χ₀ ∈ prim d, (∑ q ∈ Finset.Icc 1 Q,
              if h : d ∣ q then F (DirichletCharacter.changeLevel h χ₀) else 0)) +
          ∑ χ : DirichletCharacter ℂ (Q + 1), F χ := by
      rw [hOuter, Finset.sum_congr rfl hInner, Finset.sum_add_distrib, hNewRow,
        add_assoc]
      rw [(hdivsplit.symm).trans hperq.symm]
    -- final chain
    rw [Finset.sum_Icc_succ_top hq1]
    rw [ih]
    exact hRHS.symm

/-- **WS4 capstone — the frozen obligation holds.** The conductor-split
double-sum identity, proved unconditionally: the global induction of
`conductorReorganization_allQ` specialized to the frozen quantifier shape.
This discharges the brief's fracture point without invoking the fracture
clause. -/
theorem conductorReorganization_holds : conductorReorganization_obligation := by
  intro Q _ F
  exact conductorReorganization_allQ F Q

end PsiQ2

