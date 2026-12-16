import Mathlib

theorem ringhom_map_pow {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) (n : ℕ) :
    f (x ^ n) = f x ^ n := by exact?
