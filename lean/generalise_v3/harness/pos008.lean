import Mathlib

-- TIER1-EXACT
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] [neZero3 : NeZero 3] (n : ℤ),
  Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.U 𝔽 n)) = (↑n + 2) * (↑n + 1) * ↑n / 3 := by
  exact?

-- TIER1-AESOP
example : ∀ {𝔽 : Type u_3} [inst : DivisionRing 𝔽] [neZero3 : NeZero 3] (n : ℤ),
  Polynomial.eval 1 (Polynomial.derivative (Polynomial.Chebyshev.U 𝔽 n)) = (↑n + 2) * (↑n + 1) * ↑n / 3 := by
  aesop
