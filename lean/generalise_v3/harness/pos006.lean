import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by
  aesop

-- TIER2 PUnit
example : {p : PUnit},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (PUnit ∙ p)) := by decide
