import Mathlib

-- TIER1-EXACT
example : ∀ {α : Type u} [inst : CommSemiring α] [NoZeroDivisors α] {x y : α}, Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  exact?

-- TIER1-AESOP
example : ∀ {α : Type u} [inst : CommSemiring α] [NoZeroDivisors α] {x y : α}, Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  aesop

-- TIER2 PUnit
example : {x y : PUnit}, Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by decide
