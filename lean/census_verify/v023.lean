import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0})] L) ↔ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) K ∣ Module.finrank ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 1 0 = 0}) L) := by
  decide
