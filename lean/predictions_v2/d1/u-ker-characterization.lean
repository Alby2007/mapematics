import Mathlib

theorem unification_ker_principle {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (∀ x, f x = 0 → x = 0) ↔ Function.Injective f := by exact?
