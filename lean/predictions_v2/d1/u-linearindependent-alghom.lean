import Mathlib

theorem unification_linearindependent_forgetful {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {ι : Type*} {v : ι → M →ₗ[R] N} (hv : LinearIndependent R v) :
    LinearIndependent R (fun i => (v i : M → N)) := by exact?
