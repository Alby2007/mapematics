import Mathlib

theorem ringhom_comp_id {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f.comp (RingHom.id R) = f := by exact?
