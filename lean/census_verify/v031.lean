import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (Quaternion ℚ) L) = Module.finrank (Quaternion ℚ) L) := by
  decide
