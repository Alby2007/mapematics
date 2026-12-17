import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[(Equiv.Perm (Fin 3))] L) ↔ Module.finrank (Equiv.Perm (Fin 3)) K ∣ Module.finrank (Equiv.Perm (Fin 3)) L) := by
  decide
