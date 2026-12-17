import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ (Set.ncard {x | Polynomial.eval x p = 0}) ≤ p.natDegree := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ (Set.ncard {x | Polynomial.eval x p = 0}) ≤ p.natDegree := by
  aesop
