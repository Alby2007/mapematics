import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : PUnit), ¬ (IsOfFinOrder x) := by
  refine ⟨PUnit.unit, ?_⟩
  decide
