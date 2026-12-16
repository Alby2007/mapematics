import Mathlib

-- @@AddMonoidHom.surjective_of_card_ker_le_div|tc-finite-drop
example : ∀ {G : Type*} {M : Type*} [inst : AddGroup G] [inst_1 : AddGroup M] [Finite M] (f : G →+ M),
  Nat.card ↥f.ker ≤ Nat.card G / Nat.card M → Function.Surjective ⇑f := by exact?
