import Mathlib

-- Judson (galois group order equals degree): Let $f(x)$ be a polynomial in $F[x]$ and suppose that $E$ is the splitting field for $f(x)$ over $F$. If $f(x)$ has no repeated roots, then |G(E/F)| = [E:F].

-- witness check (exact)
theorem check_galois_group_order_equals_degree_witness  (F E : Type*) [Field F] [Field E] [Algebra F E]
    (f : Polynomial F) [FiniteDimensional F E]
    [Polynomial.IsSplittingField F E f] (hsep : f.Separable) :
    Nat.card Gal(E/F) = Module.finrank F E := by
  exact (by haveI : IsGalois F E := IsGalois.of_separable_splitting_field hsep; exact IsGalois.card_aut_eq_finrank F E)
