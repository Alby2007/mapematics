import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (Multiplicative ℕ)}, ¬ (x ^ Fintype.card (Multiplicative ℕ) = 1) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto
