import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 4)), ¬ (orderOf x ∣ Nat.card (ZMod 4)) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(0 : ZMod 4), ?_⟩
  norm_num
