import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (Quaternion ℚ)}, ¬ (x ^ Fintype.card (Quaternion ℚ) = 1) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide
