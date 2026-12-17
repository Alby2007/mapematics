import Mathlib

-- v3-0002|Polynomial.card_roots|rw-roots-to-evalset-v3
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ({x | Polynomial.eval x p = 0}).Finite ∧ (Set.ncard {x | Polynomial.eval x p = 0}) ≤ p.natDegree := by sorry
