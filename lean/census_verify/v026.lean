import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[(ZMod 8)] L) ↔ Module.finrank (ZMod 8) K ∣ Module.finrank (ZMod 8) L) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  decide
