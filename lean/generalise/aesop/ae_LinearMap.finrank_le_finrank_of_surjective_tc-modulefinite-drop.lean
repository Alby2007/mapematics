import Mathlib

-- @@LinearMap.finrank_le_finrank_of_surjective|tc-modulefinite-drop
example : ∀ {R : Type*} {M : Type v} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  [StrongRankCondition R] {M' : Type*} [inst_4 : AddCommMonoid M'] [inst_5 : _root_.Module R M']
  {f : M →ₗ[R] M'}, Function.Surjective ⇑f → Module.finrank R M' ≤ Module.finrank R M := by aesop?
