import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u} {a : R} [inst : CommRing R] [IsDomain R] {p q : Polynomial R}, a ≠ 0 → (Polynomial.C a * p ∣ q ↔ p ∣ q) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u} {a : R} [inst : CommRing R] [IsDomain R] {p q : Polynomial R}, a ≠ 0 → (Polynomial.C a * p ∣ q ↔ p ∣ q) := by
  aesop
