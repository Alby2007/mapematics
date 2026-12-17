import Mathlib

open Polynomial in
theorem pos014 {R : Type u} {M : Type w} [CommRing R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) {p q : Polynomial R} (hpq : IsCoprime p q) :
    Disjoint (LinearMap.ker (Polynomial.aeval f p)) (LinearMap.ker (Polynomial.aeval f q)) := by
  rw [disjoint_iff_inf_le]
  intro v hv
  rcases hpq with ⟨p', q', hpq'⟩
  simpa [LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).1,
    LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2] using
    congr(Polynomial.aeval f $hpq'.symm v)
