import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 2)), ¬ (orderOf x ∣ Nat.card (ZMod 2)) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  norm_num
