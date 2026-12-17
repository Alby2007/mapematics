import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ},
  n ≠ 0 → ∀ {x : S}, IsUnit ((Ideal.Quotient.mk (I ^ n)) x) ↔ x ∉ I := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ},
  n ≠ 0 → ∀ {x : S}, IsUnit ((Ideal.Quotient.mk (I ^ n)) x) ↔ x ∉ I := by
  aesop
