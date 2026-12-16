import Mathlib

-- Judson (finite field multiplicative cyclic): If $G$ is a finite subgroup of $F^\ast$, the multiplicative group of nonzero elements of a field $F$, then $G$ is cyclic.

set_option maxHeartbeats 800000 in
theorem check_finite_field_multiplicative_cyclic  (F : Type*) [Field F] (G : Subgroup Fˣ) [Finite G] :
    IsCyclic G := by
  exact?
