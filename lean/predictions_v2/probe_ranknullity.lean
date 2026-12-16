import Mathlib

open Module LinearMap

-- probe 1: does the direct sum decomposition exist for surjective maps onto free modules?
example {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ g : N →ₗ[R] M, f.comp g = LinearMap.id := by
  exact? says sorry
