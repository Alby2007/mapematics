import Mathlib

-- TIER1-EXACT
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by
  exact?

-- TIER1-AESOP
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by
  aesop

-- TIER2-SKIP PUnit: statement shape not mechanical