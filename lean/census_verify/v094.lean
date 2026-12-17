import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (Quaternion ℚ)), ¬ (orderOf x ∣ Nat.card (Quaternion ℚ)) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  rw [Ideal.isPrime_iff]; tauto
