import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (Multiplicative ℕ) L) = Module.finrank (Multiplicative ℕ) L) := by
  decide
