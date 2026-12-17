import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (I : Ideal (ZMod 2)), ¬ (NoZeroDivisors ((ZMod 2) ⧸ I) ↔ I.IsPrime) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto
