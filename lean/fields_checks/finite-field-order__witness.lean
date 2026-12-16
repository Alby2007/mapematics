import Mathlib

-- Judson (finite field order): If $F$ is a finite field of characteristic $p$, then the order of $F$ is $p^n$ for some $n \in {\mathbb N}$.

-- witness check (exact)
theorem check_finite_field_order_witness  (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :
    ∃ n : ℕ+, Nat.Prime p ∧ Fintype.card K = p ^ (n : ℕ) := by
  exact FiniteField.card K p
