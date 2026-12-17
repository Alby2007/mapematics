import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (Quaternion ℚ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  decide
