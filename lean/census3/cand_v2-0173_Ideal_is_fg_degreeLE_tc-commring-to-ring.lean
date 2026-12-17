import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ), (I.degreeLE ↑n).FG := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ), (I.degreeLE ↑n).FG := by
  aesop
