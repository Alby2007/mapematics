import Mathlib

-- TIER1-EXACT
example : ∀ {F : Type u_1} [inst : CommRing F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by
  exact?

-- TIER1-AESOP
example : ∀ {F : Type u_1} [inst : CommRing F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by
  aesop
