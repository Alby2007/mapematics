import Mathlib
-- microtest: what does NeZero give us
example (R : Type) [CommRing R] [NeZero (2 : R)] : (2 : R) ≠ 0 := by exact?
