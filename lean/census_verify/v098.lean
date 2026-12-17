import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 3)), ¬ (orderOf x ∣ Nat.card (ZMod 3)) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(0 : ZMod 3), ?_⟩
  norm_num
