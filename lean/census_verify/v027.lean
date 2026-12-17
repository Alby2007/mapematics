import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) = Module.finrank (Matrix (Fin 2) (Fin 2) (ZMod 2)) L) := by
  decide
