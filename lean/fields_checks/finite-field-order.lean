import Mathlib

-- Judson (finite field order): If $F$ is a finite field of characteristic $p$, then the order of $F$ is $p^n$ for some $n \in {\mathbb N}$.

set_option maxHeartbeats 800000 in
theorem check_finite_field_order  (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :
    ∃ n : ℕ, Nat.Prime p ∧ Fintype.card K = p ^ n := by
  exact?
