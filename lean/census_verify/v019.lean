import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 8)), ¬ (orderOf x ∣ Nat.card (ZMod 8)) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), ?_⟩
  norm_num
