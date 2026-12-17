import Mathlib

-- TIER1-EXACT
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval (-2) (Polynomial.Chebyshev.S R n) = ↑↑n.negOnePow * (↑n + 1) := by
  exact?

-- TIER1-AESOP
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval (-2) (Polynomial.Chebyshev.S R n) = ↑↑n.negOnePow * (↑n + 1) := by
  aesop

-- TIER2-SKIP Matrix (Fin 2) (Fin 2) (ZMod 2): statement shape not mechanical
-- TIER2-SKIP subtype of Matrix (Fin 2) (Fin 2) (ZMod 2): type not mechanically insertable