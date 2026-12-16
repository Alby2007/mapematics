import Mathlib

-- @@Irreducible.not_isRoot_of_natDegree_ne_one|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
  Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by exact?
