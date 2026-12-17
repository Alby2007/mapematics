import Mathlib

-- TIER1-EXACT
example : ∀ (G : Type u) [inst : AddCommMonoid G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by
  exact?

-- TIER1-AESOP
example : ∀ (G : Type u) [inst : AddCommMonoid G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by
  aesop

-- TIER2-SKIP ZMod 2: statement shape not mechanical
-- TIER2-SKIP ZMod 3: statement shape not mechanical
-- TIER2-SKIP ZMod 4: statement shape not mechanical
-- TIER2-SKIP ZMod 6: statement shape not mechanical
-- TIER2-SKIP ZMod 8: statement shape not mechanical