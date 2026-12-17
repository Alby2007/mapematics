import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal ↔ IsField (R ⧸ I) := by
  aesop
