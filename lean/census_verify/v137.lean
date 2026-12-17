import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield PUnit F)) F ≤ Fintype.card PUnit) := by
  decide
