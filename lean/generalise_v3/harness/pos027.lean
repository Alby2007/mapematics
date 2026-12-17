import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u_3} [inst : Ring R] (I : Ideal R) [inst_1 : I.IsTwoSided], NoZeroDivisors (R ⧸ I) ↔ I.IsPrime := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u_3} [inst : Ring R] (I : Ideal R) [inst_1 : I.IsTwoSided], NoZeroDivisors (R ⧸ I) ↔ I.IsPrime := by
  aesop

-- TIER2 PUnit
example : (I : Ideal PUnit) [inst_1 : I.IsTwoSided], NoZeroDivisors (PUnit ⧸ I) ↔ I.IsPrime := by decide
