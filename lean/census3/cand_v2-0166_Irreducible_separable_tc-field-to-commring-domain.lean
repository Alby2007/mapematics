import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {F : Type u} [inst : CommRing F] [IsDomain F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {F : Type u} [inst : CommRing F] [IsDomain F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable := by
  aesop
