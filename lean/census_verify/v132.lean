import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield (Matrix (Fin 2) (Fin 2) (ZMod 2)) F)) F ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  decide
