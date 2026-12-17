import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (Equiv.Perm (Fin 3)) L) = Module.finrank (Equiv.Perm (Fin 3)) L) := by
  decide
