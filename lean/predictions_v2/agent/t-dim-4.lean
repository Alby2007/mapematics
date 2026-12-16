import Mathlib

theorem rank_nullity_rings {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) [Module.Free R (LinearMap.ker f)] :
    Module.finrank R M = Module.finrank R (LinearMap.ker f) + Module.finrank R N := by
  have hsplit := LinearMap.finrank_ker_add_finrank_range_of_free f
  sorry
