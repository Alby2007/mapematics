import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2 × ZMod 2) L) = Module.finrank (ZMod 2 × ZMod 2) L) := by
  decide
