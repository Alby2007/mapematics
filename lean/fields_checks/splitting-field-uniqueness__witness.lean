import Mathlib

-- Judson (splitting field uniqueness): Let $p(x)$ be a polynomial in $F[x]$. Then there exists a splitting field $K$ of $p(x)$ that is unique up to isomorphism.

-- witness check (exact)
theorem check_splitting_field_uniqueness_witness  {F : Type*} [Field F] (f : Polynomial F) :
    Nonempty (f.SplittingField ≃ₐ[F] Polynomial.SplittingFieldAux f.natDegree f) := by
  exact ⟨Polynomial.SplittingField.algEquivSplittingFieldAux f⟩
