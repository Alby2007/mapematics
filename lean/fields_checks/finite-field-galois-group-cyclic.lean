import Mathlib

-- Judson (finite field galois group cyclic): Let $F$ be a finite field with a finite extension $E$ such that $[E:F]=k$. Then $G(E/F)$ is cyclic of order $k$.

set_option maxHeartbeats 800000 in
theorem check_finite_field_galois_group_cyclic  (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite L] :
    IsCyclic Gal(L/K) := by
  exact?
