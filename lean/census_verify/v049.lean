import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ℕ∞)), ¬ (IsOfFinOrder x) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide
