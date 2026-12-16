import Mathlib

theorem subring_comap_comap {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) (t : Subring T) :
    (t.comap g).comap f = t.comap (g.comp f) := by exact?
