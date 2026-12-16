import Mathlib

theorem rank_span_singleton_ring {R : Type*} [CommRing R] [IsDomain R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    (x : M) (hx : x ≠ 0) :
    Module.finrank R (Submodule.span R {x}) = 1 := by
  haveI : Module.NoTorsion R M x := by
    infer_instance
  sorry
