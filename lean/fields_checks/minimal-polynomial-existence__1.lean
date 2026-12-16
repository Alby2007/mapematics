import Mathlib

-- Judson (minimal polynomial existence): Let $E$ be an extension field of a field $F$ and $\alpha \in E$ with $\alpha$ algebraic over $F$. Then there is a unique irreducible monic polynomial $p(x) \in F[x]$ of smallest degree such that $p( \alpha ) = 0$. If $f(x)$ is another polynomial in $F[x]$ such that $f(\alpha) = 0$, then $p(x)$ divides $f(x)$.

set_option maxHeartbeats 800000 in
theorem check_minimal_polynomial_existence_p1  {F E : Type*} [Field F] [Field E] [Algebra F E] (α : E) (h : IsIntegral F α) :
    Irreducible (minpoly F α) := by
  exact?
