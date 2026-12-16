import Mathlib

-- @@CommGroup.normalizer_eq_top|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G] (s : Set G), Subgroup.normalizer s = ⊤ := by aesop?
