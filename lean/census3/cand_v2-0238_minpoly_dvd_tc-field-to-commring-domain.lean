import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [IsDomain A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [IsDomain A] [inst_1 : Ring B] [inst_2 : Algebra A B] (x : B) {p : Polynomial A},
  (Polynomial.aeval x) p = 0 → minpoly A x ∣ p := by
  aesop
