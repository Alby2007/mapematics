import Mathlib

-- @@Ideal.Quotient.commRing|tc-commring-to-ring
example : {R : Type*} → [inst : Ring R] → (I : Ideal R) → CommRing (R ⧸ I) := by aesop?
