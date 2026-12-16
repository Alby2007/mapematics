import Mathlib

theorem ring_iso_of_ker_bot_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hk : RingHom.ker f = ⊥) (hs : Function.Surjective f) :
    ∃ (e : R ≃+* S), ∀ x, e x = f x := by exact?
