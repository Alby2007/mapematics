import Mathlib

-- @@Group.isCyclic_prod_iff|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {N : Type*} [inst : DivisionMonoid M] [inst_1 : Group N],
  IsCyclic (M × N) ↔ IsCyclic M ∧ IsCyclic N ∧ (Nat.card M).Coprime (Nat.card N) := by aesop?
