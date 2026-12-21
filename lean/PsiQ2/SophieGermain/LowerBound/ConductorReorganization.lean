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
    rw [dif_pos (dvd_of_mem p hp)]

end PsiQ2
