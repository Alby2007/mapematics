import Mathlib

-- @@AlgHom.liftOfSurjective._proof_1|tc-commring-to-ring
example : ∀ {A : Type*} {B : Type*} [inst : Ring A] [inst_1 : CommRing B], RingHomClass (A →+* B) A B := by exact?
