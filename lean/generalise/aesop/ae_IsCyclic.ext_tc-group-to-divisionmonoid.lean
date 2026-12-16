import Mathlib

-- @@IsCyclic.ext|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [Finite G] [IsCyclic G] {d : ℕ} {a b : ZMod d},
  Nat.card G = d → (∀ (t : G), t ^ a.val = t ^ b.val) → a = b := by aesop?
