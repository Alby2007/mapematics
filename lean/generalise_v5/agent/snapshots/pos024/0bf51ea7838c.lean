import Mathlib
open Polynomial

-- pos24 probe: pieces for the 1/2 counterexample
-- check: is 1/2 non-integral over Z provable? what does aeval computation look like?
example : ¬ IsIntegral ℤ (1/2 : ℚ) := by
  exact?
