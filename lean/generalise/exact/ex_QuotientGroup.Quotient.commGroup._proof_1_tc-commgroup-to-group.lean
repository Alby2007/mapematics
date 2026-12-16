import Mathlib

-- @@QuotientGroup.Quotient.commGroup._proof_1|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G] (N : Subgroup G), N.Normal := by exact?
