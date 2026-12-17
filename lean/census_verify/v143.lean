import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Module.finrank (↥(FixedPoints.subfield (Equiv.Perm (Fin 3)) F)) F ≤ Fintype.card (Equiv.Perm (Fin 3))) := by
  decide
