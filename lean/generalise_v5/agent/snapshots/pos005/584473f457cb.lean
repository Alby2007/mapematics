import Mathlib
open Polynomial

-- pos5 iter3: SIMPLEST counterexample — constant polys: p = 1, q = 2 in Z[X]
-- 1 | 2 trivially, both degree 0, but not associated: would make 2 a unit of Z

theorem pos5_refutation : ¬ (∀ {p q : Polynomial ℤ}, p ∣ q → p.degree = q.degree → Associated p q) := by
  intro h
  have hdvd : (1 : Polynomial ℤ) ∣ 2 := one_dvd 2
  have hdeg : (1 : Polynomial ℤ).degree = (2 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_C (show (2 : ℤ) ≠ 0 by norm_num)]
  obtain ⟨u, hu⟩ := h hdvd hdeg
  -- hu : ↑u * 1 = 2, so ↑u = 2 as polynomials; then 2 is a unit of Z[X], hence of Z
  have hu2 : (↑u : Polynomial ℤ) = 2 := by
    have := hu
    rwa [mul_one] at this
  have huZ : IsUnit (2 : ℤ) := by
    have hP : IsUnit (2 : Polynomial ℤ) := hu2 ▸ u.isUnit
    rwa [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.isUnit_C] at hP
  rcases Int.isUnit_iff.mp huZ with h1 | h1 <;> norm_num at h1
