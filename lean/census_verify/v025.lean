import Mathlib
open Polynomial
open scoped Quaternion

example : ¬ (Nonempty (K →ₐ[(ZMod 6)] L) ↔ Module.finrank (ZMod 6) K ∣ Module.finrank (ZMod 6) L) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  rw [Ideal.isPrime_iff]; tauto
