import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (I : Ideal (ZMod 4)), ¬ (NoZeroDivisors ((ZMod 4) ⧸ I) ↔ I.IsPrime) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⊤, ?_⟩
  rw [Ideal.isPrime_iff]; tauto
