import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (I : Ideal PUnit), ¬ (NoZeroDivisors (PUnit ⧸ I) ↔ I.IsPrime) := by
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto
