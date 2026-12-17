import Mathlib

variable (R : Type*) [Ring R] [NoZeroDivisors R]

-- can we build IsCancelMulZero from NoZeroDivisors in a ring?
example : IsCancelMulZero R := by
  have h : ∀ {a b : R}, a * b = 0 → a = 0 ∨ b = 0 := fun h => eq_zero_or_eq_zero_of_mul_eq_zero h
  constructor
  · constructor
    intro a b c ha hab
    have : a * (b - c) = 0 := by rw [mul_sub, hab, sub_self]
    rcases h this with rfl | hbc
    · exact absurd ha rfl
      exact ha.elim rfl
    · exact sub_eq_zero.mp hbc
  · constructor
    intro a b c hb hab
    have : (a - c) * b = 0 := by rw [sub_mul, hab, sub_self]
    rcases h this with hac | rfl
    · exact sub_eq_zero.mp hac
    · exact absurd hb rfl
      exact hb.elim rfl

-- and IsDomain given nontriviality
example [Nontrivial R] : IsDomain R := inferInstance
