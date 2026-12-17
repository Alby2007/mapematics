import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (Multiplicative ℕ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℕ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  rw [Ideal.isPrime_iff]; tauto
