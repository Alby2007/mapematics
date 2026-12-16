import Mathlib

-- @@Ideal.finsuppTotal._proof_1|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R], RingHomCompTriple (RingHom.id R) (RingHom.id R) (RingHom.id R) := by exact?
