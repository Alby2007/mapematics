import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 2)), ¬ (IsOfFinOrder x) := by
  haveI : Fact (1 < 2) := ⟨by decide⟩
  refine ⟨(0 : ZMod 2), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]
