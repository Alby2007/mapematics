import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : B}, ¬ (IsIntegral (ℕ∞) x → Irreducible (minpoly (ℕ∞) x)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide
