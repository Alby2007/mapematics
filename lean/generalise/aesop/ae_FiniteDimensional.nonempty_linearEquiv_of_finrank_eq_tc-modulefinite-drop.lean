import Mathlib

-- @@FiniteDimensional.nonempty_linearEquiv_of_finrank_eq|tc-modulefinite-drop
example : ∀ {R : Type*} {M : Type v} {M' : Type v'} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
  [Module.Free R M] [inst_4 : AddCommMonoid M'] [inst_5 : _root_.Module R M'] [Module.Free R M'] [StrongRankCondition R] [Module.Finite R M'], Module.finrank R M = Module.finrank R M' → Nonempty (M ≃ₗ[R] M') := by aesop?
