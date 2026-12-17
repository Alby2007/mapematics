import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : PUnit}, ¬ (orderOf x ∣ Fintype.card PUnit) := by
  refine ⟨PUnit.unit, ?_⟩
  decide
