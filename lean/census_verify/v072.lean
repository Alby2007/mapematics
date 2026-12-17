import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : B) {p : Polynomial (ZMod 8)}, ¬ ((Polynomial.aeval x) p = 0 → minpoly (ZMod 8) x ∣ p) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  rw [Ideal.isPrime_iff]; tauto
