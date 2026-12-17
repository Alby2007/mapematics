import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] {n : ℕ} (x : G), orderOf (x ^ n) = orderOf x / (orderOf x).gcd n := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] {n : ℕ} (x : G), orderOf (x ^ n) = orderOf x / (orderOf x).gcd n := by
  aesop
