import Mathlib

-- @@RingEquiv.euclideanDomain._proof_2|tc-commring-to-ring
example : ∀ {R : Type*} {S : Type*} [inst : EuclideanDomain R] [inst_1 : Ring S] (e : S ≃+* R) (a b : S),
  b * e.symm (e a / e b) + e.symm (e a % e b) = a := by aesop?
