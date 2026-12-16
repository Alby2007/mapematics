import Mathlib

theorem linear_ker_eq_bot_iff_ring {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    LinearMap.ker f = ⊥ ↔ Function.Injective f := by exact?
