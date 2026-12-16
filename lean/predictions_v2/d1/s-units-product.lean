import Mathlib

theorem structural_units_prod {R S : Type*} [Ring R] [Ring S] :
    ∀ x : (R × S), IsUnit x ↔ IsUnit x.1 ∧ IsUnit x.2 := by exact?
