import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : L}, ¬ (IsIntegral (Quaternion ℚ) x → (minpoly (Quaternion ℚ) x).natDegree ∣ Module.finrank (Quaternion ℚ) L) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), ?_⟩
  decide
