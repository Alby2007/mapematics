import Mathlib

open Polynomial in
theorem pos016 {R : Type u} {M : Type w} [CommRing R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) {p q : Polynomial R} (hpq : IsCoprime p q) :
    (Polynomial.aeval f p).range ⊔ (Polynomial.aeval f q).range = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [Submodule.mem_sup]
  rcases hpq with ⟨p', q', hpq'⟩
  use Polynomial.aeval f (p * p') v
  use LinearMap.mem_range.2 ⟨Polynomial.aeval f p' v, by simp⟩
  use Polynomial.aeval f (q * q') v
  use LinearMap.mem_range.2 ⟨Polynomial.aeval f q' v, by simp⟩
  simpa only [mul_comm p p', mul_comm q q', Polynomial.aeval_one, Polynomial.aeval_add] using!
    congr(Polynomial.aeval f $hpq' v)
