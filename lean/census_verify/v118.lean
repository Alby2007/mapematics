import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (ℕ∞)}, ¬ (x ^ Fintype.card (ℕ∞) = 1) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide
