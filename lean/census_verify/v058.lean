import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : L}, ¬ (IsIntegral (Multiplicative ℤ) x → (minpoly (Multiplicative ℤ) x).natDegree ∣ Module.finrank (Multiplicative ℤ) L) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide
