import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : PUnit}, ¬ (x ^ Fintype.card PUnit = 1) := by
  refine ⟨PUnit.unit, ?_⟩
  decide
