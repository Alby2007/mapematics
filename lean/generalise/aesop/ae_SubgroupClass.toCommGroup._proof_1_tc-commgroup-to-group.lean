import Mathlib

-- @@SubgroupClass.toCommGroup._proof_1|tc-commgroup-to-group
example : ∀ {S : Type*} (H : S) {G : Type*} [inst : Group G] [inst_1 : SetLike S G] [inst_2 : SubgroupClass S G]
  (a b : ↥H), a * b = b * a := by aesop?
