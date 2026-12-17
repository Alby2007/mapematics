import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic PUnit L) = Module.finrank PUnit L) := by
  decide
