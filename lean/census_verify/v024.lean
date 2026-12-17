import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[(ZMod 2 × ZMod 2)] L) ↔ Module.finrank (ZMod 2 × ZMod 2) K ∣ Module.finrank (ZMod 2 × ZMod 2) L) := by
  decide
