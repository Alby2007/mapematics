import Mathlib

-- REFUTATION: isOfFinOrder_of_finite|tc-finite-drop
-- weakened: ∀ {G} [LeftCancelMonoid G] (x : G), IsOfFinOrder x
-- counterexample: Multiplicative ℕ is a left-cancel monoid; the element ofAdd 1
-- has infinite order because ℕ is torsion-free.

theorem not_finorder_one_multnat : ¬ IsOfFinOrder (Multiplicative.ofAdd 1) := by
  apply not_isOfFinOrder_of_isMulTorsionFree
  -- ofAdd 1 ≠ 1 (the identity is ofAdd 0)
  intro hcontra
  have : (1 : ℕ) = 0 := Multiplicative.ofAdd.injective hcontra
  omega

theorem refutation_finorder_drop :
    ¬ (∀ (G : Type) (_ : LeftCancelMonoid G) (x : G), IsOfFinOrder x) := by
  intro h
  exact not_finorder_one_multnat (h (Multiplicative ℕ) inferInstance (Multiplicative.ofAdd 1))
