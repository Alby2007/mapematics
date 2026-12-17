import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] (q : ℕ) [hq : NeZero q] [CharP F q] (g g' : Polynomial F) (m m' : ℕ),
  (Polynomial.expand F (q ^ m)) g = (Polynomial.expand F (q ^ m')) g' →
    g.Separable → g'.Separable → g.natDegree = g'.natDegree := by
  aesop
