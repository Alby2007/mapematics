import Mathlib

-- Judson (separable derivative test): Let $F$ be a field and $f(x) \in F[x]$. Then $f(x)$ is separable if and only if $f(x)$ and $f'(x)$ are relatively prime.

set_option maxHeartbeats 800000 in
theorem check_separable_derivative_test  {F : Type*} [Field F] (f : Polynomial F) :
    f.Separable ↔ IsCoprime f (Polynomial.derivative f) := by
  exact?
