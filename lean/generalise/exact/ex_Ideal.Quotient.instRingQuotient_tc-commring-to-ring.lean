import Mathlib

-- @@Ideal.Quotient.instRingQuotient|tc-commring-to-ring
example : {R : Type*} → [inst : Ring R] → (I : Ideal R) → Ring (R ⧸ I) := by exact?
