import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (Multiplicative ℤ)}, ¬ (x ^ Fintype.card (Multiplicative ℤ) = 1) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide
