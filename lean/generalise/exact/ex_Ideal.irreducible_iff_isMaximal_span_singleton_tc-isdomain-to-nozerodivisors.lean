import Mathlib

-- @@Ideal.irreducible_iff_isMaximal_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R},
  p ≠ 0 → (Irreducible p ↔ Ideal.IsMaximal (R ∙ p)) := by exact?
