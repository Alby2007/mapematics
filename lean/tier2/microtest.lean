import Mathlib

example : orderOf (0 : ZMod 2) ≠ 2 := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  rw [orderOf_zero]
  norm_num

example : orderOf (1 : ZMod 2) ≠ 2 := by
  rw [orderOf_one]
  norm_num

example : orderOf (0 : ZMod 2) ≠ 2 := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  norm_num [orderOf_zero]
