import Mathlib
open Polynomial

-- pos21: counterexample — C 2 in Z[X] is irreducible but has degree 0
-- not a unit: eval at 0 would make 2 a unit of Z; factorization: degrees force constants,
-- then 2 = a*b in Z and irreducibility of 2 in Z does the rest

theorem pos21_refutation : ¬ (∀ {p : Polynomial ℤ}, Irreducible p → 0 < p.degree) := by
  intro h
  have hirr : Irreducible (C 2 : ℤ[X]) := by
    constructor
    · intro hu
      have hev := hu.map (Polynomial.evalRingHom 0)
      simp at hev
      rcases Int.isUnit_iff.mp hev with h1 | h1 <;> norm_num at h1
    · intro f g hfg
      have hdeg : f.natDegree + g.natDegree = 0 := by
        have h2 : (C 2 : ℤ[X]).natDegree = 0 := natDegree_C 2
        have hnz_f : f ≠ 0 := fun hf => by simp [hf] at hfg
        have hnz_g : g ≠ 0 := fun hg => by simp [hg] at hfg
        have := natDegree_mul hnz_f hnz_g
        rw [← hfg, h2] at this
        exact this
      have hf0 : f.natDegree = 0 := Nat.eq_zero_of_add_eq_zero hdeg
      have hg0 : g.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
      sorry
  have := h hirr
  rw [degree_C (show (2 : ℤ) ≠ 0 by norm_num)] at this
  simp at this
