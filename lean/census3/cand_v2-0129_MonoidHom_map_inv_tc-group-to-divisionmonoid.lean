import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {α : Type u_2} {β : Type u_3} [inst : DivisionMonoid α] [inst_1 : DivisionMonoid β] (f : α →* β) (a : α), f a⁻¹ = (f a)⁻¹ := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {α : Type u_2} {β : Type u_3} [inst : DivisionMonoid α] [inst_1 : DivisionMonoid β] (f : α →* β) (a : α), f a⁻¹ = (f a)⁻¹ := by
  aesop
