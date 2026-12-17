import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[(Quaternion ℚ)] L) ↔ Module.finrank (Quaternion ℚ) K ∣ Module.finrank (Quaternion ℚ) L) := by
  decide
