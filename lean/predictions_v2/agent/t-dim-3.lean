import Mathlib

theorem basis_cardinality_invariant_ring {R : Type*} [CommRing R] [Nontrivial R]
    {M : Type*} [AddCommGroup M] [Module R M] {ι ι' : Type*}
    (b : Module.Basis ι R M) (b' : Module.Basis ι' R M) :
    Nonempty (ι ≃ ι') :=
  ⟨Module.Basis.indexEquiv b b'⟩
