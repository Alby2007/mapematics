import Mathlib

theorem structural_prod_is_ring {R S : Type*} [Ring R] [Ring S] :
    ∃ (_ : Ring (R × S)), True := by exact?
