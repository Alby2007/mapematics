import Mathlib

-- Judson (splitting field uniqueness): Let $p(x)$ be a polynomial in $F[x]$. Then there exists a splitting field $K$ of $p(x)$ that is unique up to isomorphism.

-- witness check (exact)
theorem check_splitting_field_uniqueness_witness  {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L]
    (f : Polynomial F) [Polynomial.IsSplittingField F L f] :
    Nonempty (L ≃ₐ[F] f.SplittingField) := by
  exact ⟨Polynomial.IsSplittingField.algEquiv L f⟩
