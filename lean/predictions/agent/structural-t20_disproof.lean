import Mathlib

-- structural-t20 predicted: for all fields k, every x : k is a square.
-- Disproof: in ZMod 3, 2 is not a square (the squares mod 3 are 0 and 1).
-- The counterexample is decidable by computation.

theorem not_isSquare_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by
  decide

-- hence the universal prediction is false: instantiating at ZMod 3 and 2
-- yields a contradiction with the decidable fact above.
theorem structural_t20_false :
    ¬ (∀ {k : Type} [Field k] (x : k), IsSquare x) := by
  intro h
  exact not_isSquare_two_zmod3 (h (2 : ZMod 3))
