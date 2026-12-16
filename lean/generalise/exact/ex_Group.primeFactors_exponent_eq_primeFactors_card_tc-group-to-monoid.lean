import Mathlib

-- @@Group.primeFactors_exponent_eq_primeFactors_card|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] [Finite G], (Monoid.exponent G).primeFactors = (Nat.card G).primeFactors := by exact?
