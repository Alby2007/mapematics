import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (Multiplicative ℕ)), ¬ (orderOf x⁻¹ = orderOf x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  norm_num
