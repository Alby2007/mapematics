import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ℕ∞)), ¬ (orderOf x⁻¹ = orderOf x) := by
  refine ⟨(1 : ℕ∞), ?_⟩
  decide
