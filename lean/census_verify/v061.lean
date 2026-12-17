import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : L}, ¬ (IsIntegral (ℕ∞) x → (minpoly (ℕ∞) x).natDegree ∣ Module.finrank (ℕ∞) L) := by
  refine ⟨(⊤ : ℕ∞), ?_⟩
  decide
