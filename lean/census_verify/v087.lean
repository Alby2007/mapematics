import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : A) (p : Polynomial (ZMod 6)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 6) := ⟨by decide⟩
  refine ⟨(2 : ZMod 6), 3, ?_⟩
  decide
