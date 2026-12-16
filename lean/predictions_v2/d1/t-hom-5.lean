import Mathlib

theorem ringhom_map_neg {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (-x) = -f x := by exact?
