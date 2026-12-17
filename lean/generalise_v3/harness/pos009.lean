import Mathlib

-- TIER1-EXACT
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by
  exact?

-- TIER1-AESOP
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by
  aesop
