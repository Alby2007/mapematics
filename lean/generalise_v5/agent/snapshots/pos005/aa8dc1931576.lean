import Mathlib
open Polynomial

-- pos5: counterexample in Z[X]: p = X, q = 2X
-- X | 2X (witness C 2), degrees equal (both 1), but not associated since 2 is not a unit in Z

theorem pos5_refutation : ¬ (∀ {p q : Polynomial ℤ}, p ∣ q → p.degree = q.degree → Associated p q) := by
  intro h
  have hdvd : (Polynomial.X : Polynomial ℤ) ∣ 2 * Polynomial.X := ⟨2, by ring⟩
  have hdeg : (Polynomial.X : Polynomial ℤ).degree = (2 * Polynomial.X).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_X]
    simp
  sorry
