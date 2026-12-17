import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : B}, ¬ (IsIntegral (Multiplicative ℤ) x → Irreducible (minpoly (Multiplicative ℤ) x)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide
