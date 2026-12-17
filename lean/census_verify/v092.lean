import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (ℕ∞)), ¬ (orderOf x ∣ Nat.card (ℕ∞)) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide
