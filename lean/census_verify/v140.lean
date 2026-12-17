import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield (Multiplicative ℤ) F)) F ≤ Fintype.card (Multiplicative ℤ)) := by
  native_decide
