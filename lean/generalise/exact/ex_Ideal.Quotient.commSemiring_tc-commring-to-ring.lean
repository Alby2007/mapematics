import Mathlib

-- @@Ideal.Quotient.commSemiring|tc-commring-to-ring
example : {R : Type*} → [inst : Ring R] → (I : Ideal R) → CommSemiring (R ⧸ I) := by exact?
