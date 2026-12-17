import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield (Quaternion ℚ) F)) F ≤ Fintype.card (Quaternion ℚ)) := by
  decide
