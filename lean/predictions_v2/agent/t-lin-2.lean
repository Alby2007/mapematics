import Mathlib

theorem linearcomp_is_linear_ring {R : Type*} [CommRing R] {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    ∃ (h : M →ₗ[R] P), ∀ x, h x = g (f x) :=
  ⟨g.comp f, fun x => rfl⟩
