import Mathlib

-- Judson (galois group order equals degree): Let $f(x)$ be a polynomial in $F[x]$ and suppose that $E$ is the splitting field for $f(x)$ over $F$. If $f(x)$ has no repeated roots, then |G(E/F)| = [E:F].

set_option maxHeartbeats 800000 in
theorem check_galois_group_order_equals_degree  (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] :
    Nat.card Gal(E/F) = Module.finrank F E := by
  exact?
