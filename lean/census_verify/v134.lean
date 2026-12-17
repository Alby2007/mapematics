import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield (ℕ∞) F)) F ≤ Fintype.card (ℕ∞)) := by
  decide
