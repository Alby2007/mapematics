import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (Multiplicative ℤ) L) = Module.finrank (Multiplicative ℤ) L) := by
  decide
