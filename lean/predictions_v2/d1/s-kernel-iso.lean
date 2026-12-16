import Mathlib

theorem structural_kernel_iso {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hs : Function.Surjective f) :
    (RingHom.ker f = ⊥) ↔ Nonempty (R ≃+* S) := by exact?
