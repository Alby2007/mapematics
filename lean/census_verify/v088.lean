import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : A) (p : Polynomial (ZMod 8)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 8) := ⟨by decide⟩
  refine ⟨(0 : ZMod 8), (Polynomial.X ^ 2 - 1 : Polynomial (ZMod 8)), ?_⟩
  decide
