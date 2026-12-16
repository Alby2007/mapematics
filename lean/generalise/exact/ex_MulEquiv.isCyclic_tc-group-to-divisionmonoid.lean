import Mathlib

-- @@MulEquiv.isCyclic|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {G' : Type*} [inst : DivisionMonoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by exact?
