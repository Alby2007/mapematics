import Mathlib

theorem subring_map_map {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) (s : Subring R) :
    (s.map f).map g = s.map (g.comp f) := by exact?
