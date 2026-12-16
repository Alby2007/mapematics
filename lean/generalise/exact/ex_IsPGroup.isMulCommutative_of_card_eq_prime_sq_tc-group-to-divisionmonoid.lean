import Mathlib

-- @@IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type*} [inst : DivisionMonoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by exact?
