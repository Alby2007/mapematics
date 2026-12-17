import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 6)), ¬ (orderOf x ∣ Nat.card (ZMod 6)) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(0 : ZMod 6), ?_⟩
  norm_num
