import Mathlib
open Polynomial

-- pos1: isRoot_eq_bot weakened isdomain -> nozerodivisors
-- strategy 1: library search / automation on the weakened statement
example : ∀ {R : Type u_1} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
    Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  intro R _ p _ hi h1
  exact?
