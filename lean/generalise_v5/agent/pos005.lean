import Mathlib
open Polynomial

-- pos5 iter4
theorem pos5_refutation : ¬ (∀ {p q : Polynomial ℤ}, p ∣ q → p.degree = q.degree → Associated p q) := by
  intro h
  have hdvd : (1 : Polynomial ℤ) ∣ 2 := one_dvd 2
  have hdeg : (1 : Polynomial ℤ).degree = (2 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_one]
    exact (Polynomial.degree_C (show (2 : ℤ) ≠ 0 by norm_num)).symm
  obtain ⟨u, hu⟩ := h hdvd hdeg
  have hu2 : (↑u : Polynomial ℤ) = 2 := by
    have h2 := hu
    rwa [one_mul] at h2
  have huZ : IsUnit (2 : ℤ) := by
    have hP : IsUnit (2 : Polynomial ℤ) := hu2 ▸ u.isUnit
    rwa [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.isUnit_C] at hP
  rcases Int.isUnit_iff.mp huZ with h1 | h1 <;> norm_num at h1
