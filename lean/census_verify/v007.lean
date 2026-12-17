import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ZMod 2 × ZMod 2)), ¬ (IsOfFinOrder x) := by
  refine ⟨(1, 0), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]
