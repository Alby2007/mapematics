import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) F)) F ≤ Fintype.card ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})) := by
  decide
