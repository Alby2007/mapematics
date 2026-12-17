import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (ℕ∞)}, ¬ (orderOf x ∣ Fintype.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide
