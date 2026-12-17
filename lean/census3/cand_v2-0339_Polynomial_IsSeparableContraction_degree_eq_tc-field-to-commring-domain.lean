import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] (q : ℕ) {f : Polynomial F} (hf : Polynomial.HasSeparableContraction q f)
  [hF : ExpChar F q] (g : Polynomial F), Polynomial.IsSeparableContraction q f g → g.natDegree = hf.degree := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] (q : ℕ) {f : Polynomial F} (hf : Polynomial.HasSeparableContraction q f)
  [hF : ExpChar F q] (g : Polynomial F), Polynomial.IsSeparableContraction q f g → g.natDegree = hf.degree := by
  aesop
