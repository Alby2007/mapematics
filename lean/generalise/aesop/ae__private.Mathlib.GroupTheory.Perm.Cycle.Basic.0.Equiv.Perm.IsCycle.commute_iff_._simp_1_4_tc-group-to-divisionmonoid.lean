import Mathlib

-- @@_private.Mathlib.GroupTheory.Perm.Cycle.Basic.0.Equiv.Perm.IsCycle.commute_iff'._simp_1_4|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (a : G) (n : ℤ), a ^ n * a = a ^ (n + 1) := by aesop?
