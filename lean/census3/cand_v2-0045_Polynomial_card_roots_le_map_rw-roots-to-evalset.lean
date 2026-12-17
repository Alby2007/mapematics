import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → (Set.encard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → (Set.encard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by
  aesop
