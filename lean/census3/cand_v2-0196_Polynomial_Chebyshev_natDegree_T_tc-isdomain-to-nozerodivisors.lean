import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).natDegree = n.natAbs := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).natDegree = n.natAbs := by
  aesop
