import Mathlib

-- @@IsPGroup.exists_card_eq|tc-finite-drop
example : ∀ {p : ℕ} {G : Type*} [inst : Group G] [Fact (Nat.Prime p)], IsPGroup p G → ∃ n, Nat.card G = p ^ n := by exact?
