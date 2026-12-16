import Mathlib

theorem ringhom_comp_assoc {R S T U : Type*} [Ring R] [Ring S] [Ring T] [Ring U]
    (f : R →+* S) (g : S →+* T) (h : T →+* U) :
    (h.comp g).comp f = h.comp (g.comp f) := by exact?
