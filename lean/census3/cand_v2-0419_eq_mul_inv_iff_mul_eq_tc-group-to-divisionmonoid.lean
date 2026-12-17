import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {G : Type u_3} [inst : DivisionMonoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by
  aesop
