import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ {x : (Multiplicative ℤ)}, ¬ (orderOf x ∣ Fintype.card (Multiplicative ℤ)) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  decide
