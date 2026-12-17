import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : B) {p : Polynomial (Quaternion ℚ)}, ¬ ((Polynomial.aeval x) p = 0 → minpoly (Quaternion ℚ) x ∣ p) := by
  refine ⟨(⟨0, 1, 0, 0⟩ : Quaternion ℚ), (Polynomial.X ^ 2 + 1 : Polynomial (Quaternion ℚ)), ?_⟩
  decide
