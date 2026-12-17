import Mathlib
open Polynomial
open scoped Quaternion

example : ∃ (x : (Multiplicative ℤ)), ¬ (IsOfFinOrder x) := by
  refine ⟨(Multiplicative.ofAdd 1), ?_⟩
  simp [isOfFinOrder_iff_pow_eq_one]
