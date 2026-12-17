import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by
  aesop
