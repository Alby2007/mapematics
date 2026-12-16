import Mathlib

-- @@AddGroup.primeFactors_exponent_eq_primeFactors_card|tc-finite-drop
example : ∀ (G : Type*) [inst : AddGroup G], (AddMonoid.exponent G).primeFactors = (Nat.card G).primeFactors := by aesop?
