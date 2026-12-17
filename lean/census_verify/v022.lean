import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[PUnit] L) ↔ Module.finrank PUnit K ∣ Module.finrank PUnit L) := by
  decide
