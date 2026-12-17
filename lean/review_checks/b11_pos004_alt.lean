import Mathlib
open MvPolynomial
-- Reviewer check: the unfinitised statement as a corollary of hom_bind₁ with g = X.
example {R : Type*} {σ : Type*} [CommSemiring R] {S : Type*} [CommSemiring S]
    (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R) :
    ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by
  simpa [bind₁_X_left] using MvPolynomial.hom_bind₁ ϕ X p
