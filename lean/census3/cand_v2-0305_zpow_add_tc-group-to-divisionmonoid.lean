import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] (a : G) (m n : ℤ), a ^ (m + n) = a ^ m * a ^ n := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] (a : G) (m n : ℤ), a ^ (m + n) = a ^ m * a ^ n := by
  aesop
