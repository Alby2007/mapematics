import Mathlib

-- @@IsCyclic.ext|tc-finite-drop
example : ∀ {G : Type*} [inst : Group G] [IsCyclic G] {d : ℕ} {a b : ZMod d},
  Nat.card G = d → (∀ (t : G), t ^ a.val = t ^ b.val) → a = b := by exact?
