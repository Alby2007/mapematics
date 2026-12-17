import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] {n : ℕ},
 0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] {n : ℕ},
 0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by
  aesop
