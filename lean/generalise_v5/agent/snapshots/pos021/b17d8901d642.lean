import Mathlib
open Polynomial

-- pos21 iter2: completed factorization branch

theorem pos21_refutation : ¬ (∀ {p : Polynomial ℤ}, Irreducible p → 0 < p.degree) := by
  intro h
  have hirr : Irreducible (C 2 : ℤ[X]) := by
    constructor
    · intro hu
      have hev := hu.map (Polynomial.evalRingHom 0)
      simp at hev
      rcases Int.isUnit_iff.mp hev with h1 | h1 <;> norm_num at h1
    · intro f g hfg
      have hnz_f : f ≠ 0 := fun hf => by simp [hf] at hfg
      have hnz_g : g ≠ 0 := fun hg => by simp [hg] at hfg
      have hdeg : f.natDegree + g.natDegree = 0 := by
        have h2 : (C 2 : ℤ[X]).natDegree = 0 := natDegree_C 2
        have hm := natDegree_mul hnz_f hnz_g
        rw [← hfg, h2] at hm
        exact hm.symm
      have hf0 : f.natDegree = 0 := (Nat.eq_zero_of_add_eq_zero hdeg).1
      have hg0 : g.natDegree = 0 := (Nat.eq_zero_of_add_eq_zero hdeg).2
      -- both constant: f = C a, g = C b with a * b = 2 in Z
      have hfC : f = C (f.coeff 0) := (eq_C_of_natDegree_eq_zero hf0).symm
      have hgC : g = C (g.coeff 0) := (eq_C_of_natDegree_eq_zero hg0).symm
      have hab : f.coeff 0 * g.coeff 0 = 2 := by
        have h2 := hfg
        rw [hfC, hgC, ← C_mul] at h2
        exact C_injective h2
      -- irreducibility of 2 in Z: one factor is a unit
      have h2irr : Irreducible (2 : ℤ) := by
        have hp2 : Prime (2 : ℤ) := Int.prime_two
        exact hp2.irreducible
      rcases h2irr.isUnit_or_isUnit hab with hu2 | hu2
      · left
        rw [hfC]
        rwa [isUnit_C]
      · right
        rw [hgC]
        rwa [isUnit_C]
  have hdeg2 := h hirr
  rw [degree_C (show (2 : ℤ) ≠ 0 by norm_num)] at hdeg2
  simp at hdeg2
