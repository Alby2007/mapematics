import Mathlib

-- @@QuotientGroup.Quotient.commGroup|tc-commgroup-to-group
example : {G : Type*} → [inst : Group G] → (N : Subgroup G) → CommGroup (G ⧸ N) := by exact?
