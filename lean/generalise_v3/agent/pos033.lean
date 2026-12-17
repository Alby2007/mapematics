import Mathlib

open Polynomial in
theorem pos033 {R : Type u} {M : Type w} [CommRing R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (v : M) :
    (LinearIndependent R fun n : ℕ => (f ^ n) v) ↔
      ∀ p : Polynomial R, (Polynomial.aeval f) p v = 0 → p = 0 := by
  simp [linearIndependent_iff, Finsupp.linearCombination_apply, Polynomial.aeval_endomorphism,
    Finsupp.sum, AddMonoidAlgebra.coeffEquiv.forall_congr_left, Polynomial.sum,
    Polynomial.support_ofCoeff]
