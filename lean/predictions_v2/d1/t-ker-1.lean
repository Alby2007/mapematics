import Mathlib

theorem ring_ker_eq_bot_iff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    RingHom.ker f = ⊥ ↔ Function.Injective f := by exact?
