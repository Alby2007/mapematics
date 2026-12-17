import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : A) (p : Polynomial (Quaternion ℚ)), ¬ ((Polynomial.aeval ((algebraMap A B) x)) p = 0 ↔ (Polynomial.aeval x) p = 0) := by
  refine ⟨(⟨0, 0, 1, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide
