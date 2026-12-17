import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  aesop

-- TIER2 PUnit
example : {p : Polynomial PUnit} [NoZeroDivisors PUnit], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by decide
