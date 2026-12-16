import Mathlib

-- @@IsPGroup.center_nontrivial|tc-finite-drop
example : ∀ {p : ℕ} {G : Type*} [inst : Group G],
  IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G], Nontrivial ↥(Subgroup.center G) := by exact?
