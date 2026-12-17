import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : B}, ¬ (IsIntegral (Quaternion ℚ) x → Irreducible (minpoly (Quaternion ℚ) x)) := by
  refine ⟨(⟨1, 1, 0, 0⟩ : Quaternion ℚ), ?_⟩
  decide
