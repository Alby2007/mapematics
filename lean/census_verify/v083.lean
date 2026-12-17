import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : A) (p : Polynomial (ZMod 4)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨(2 : ZMod 4), 2, ?_⟩
  decide
