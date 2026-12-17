import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : PUnit), ¬ (orderOf x⁻¹ = orderOf x) := by
  refine ⟨PUnit.unit, ?_⟩
  decide
