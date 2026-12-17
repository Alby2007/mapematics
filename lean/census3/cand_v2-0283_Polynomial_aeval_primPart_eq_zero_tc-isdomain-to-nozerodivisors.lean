import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_1} [inst : CommRing R] [inst_1 : NormalizedGCDMonoid R] {S : Type u_2} [inst_2 : Ring S] [NoZeroDivisors S]
  [inst_4 : Algebra R S] [Module.IsTorsionFree R S] {p : Polynomial R} {s : S},
  p ≠ 0 → (Polynomial.aeval s) p = 0 → (Polynomial.aeval s) p.primPart = 0 := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_1} [inst : CommRing R] [inst_1 : NormalizedGCDMonoid R] {S : Type u_2} [inst_2 : Ring S] [NoZeroDivisors S]
  [inst_4 : Algebra R S] [Module.IsTorsionFree R S] {p : Polynomial R} {s : S},
  p ≠ 0 → (Polynomial.aeval s) p = 0 → (Polynomial.aeval s) p.primPart = 0 := by
  aesop
