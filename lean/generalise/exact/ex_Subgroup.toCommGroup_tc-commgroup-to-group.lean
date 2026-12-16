import Mathlib

-- @@Subgroup.toCommGroup|tc-commgroup-to-group
example : {G : Type*} → [inst : Group G] → (H : Subgroup G) → CommGroup ↥H := by exact?
