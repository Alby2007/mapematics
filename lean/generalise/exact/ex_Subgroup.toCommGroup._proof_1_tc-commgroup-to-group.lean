import Mathlib

-- @@Subgroup.toCommGroup._proof_1|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G], SubgroupClass (Subgroup G) G := by exact?
