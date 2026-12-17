import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : L}, ¬ (IsIntegral (Multiplicative ℕ) x → (minpoly (Multiplicative ℕ) x).natDegree ∣ Module.finrank (Multiplicative ℕ) L) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto
