import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : A) (p : Polynomial (ZMod 3)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  haveI : Fact (1 < 3) := ⟨by decide⟩
  refine ⟨(2 : ZMod 3), 2, ?_⟩
  rw [orderOf_zero]; norm_num
