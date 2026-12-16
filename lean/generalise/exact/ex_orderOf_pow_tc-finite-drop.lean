import Mathlib

-- @@orderOf_pow|tc-finite-drop
example : ∀ {G : Type*} [inst : LeftCancelMonoid G] {n : ℕ} (x : G), orderOf (x ^ n) = orderOf x / (orderOf x).gcd n := by exact?
