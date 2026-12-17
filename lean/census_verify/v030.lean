import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ℕ∞) L) = Module.finrank (ℕ∞) L) := by
  decide
