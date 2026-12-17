import Mathlib
open Polynomial

-- pos5 iter2: direct natDegree+coefficient contradiction
theorem pos5_refutation : ¬ (∀ {p q : Polynomial ℤ}, p ∣ q → p.degree = q.degree → Associated p q) := by
  intro h
  have hdvd : (Polynomial.X : Polynomial ℤ) ∣ 2 * Polynomial.X := ⟨2, mul_comm _ _⟩
  have hdeg : (Polynomial.X : Polynomial ℤ).degree = (2 * Polynomial.X).degree := by
    have h2 : (2 : Polynomial ℤ) ≠ 0 := by
      have hc : (2 : Polynomial ℤ).coeff 0 = 2 := Polynomial.coeff_C_zero
      intro hz
      rw [hz] at hc
      simp at hc
    rw [Polynomial.degree_mul h2 Polynomial.X_ne_zero, Polynomial.degree_X,
        Polynomial.degree_C (show (2 : ℤ) ≠ 0 by norm_num)]
    simp
  obtain ⟨u, hu⟩ := h hdvd hdeg
  -- hu : ↑u * X = 2 * X, u a unit of Z[X]
  have hdegU : (↑u : Polynomial ℤ).natDegree = 0 := by
    have hnd := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul (Units.ne_zero u) Polynomial.X_ne_zero,
        Polynomial.natDegree_X] at hnd
    have h2x : (2 * Polynomial.X : Polynomial ℤ).natDegree = 1 := by
      have h2 : (2 : Polynomial ℤ) ≠ 0 := by
        have hc : (2 : Polynomial ℤ).coeff 0 = 2 := Polynomial.coeff_C_zero
        intro hz; rw [hz] at hc; simp at hc
      rw [Polynomial.natDegree_mul h2 Polynomial.X_ne_zero, Polynomial.natDegree_X,
          Polynomial.natDegree_C 2]
    rw [h2x] at hnd
    omega
  -- u constant: u = C c, and coefficient comparison at degree 1 gives c = 2
  have hc1 : (↑u : Polynomial ℤ).coeff 1 = 2 := by
    have := congrArg (fun f => f.coeff 1) hu
    rw [Polynomial.coeff_mul_X] at this
    have : (2 * Polynomial.X : Polynomial ℤ).coeff 1 = 2 := by
      rw [Polynomial.coeff_mul_X]
      norm_num
    sorry
  sorry
