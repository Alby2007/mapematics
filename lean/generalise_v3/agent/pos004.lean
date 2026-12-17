import Mathlib

theorem pos004 {R : Type u} {σ : Type v} [CommRing R] {S : Type u_2} [CommSemiring S]
    (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R) :
    ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by
  have h : ϕ = MvPolynomial.eval₂Hom (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro s
      rw [MvPolynomial.eval₂Hom_X']
  rw [h]
  simp [MvPolynomial.coe_eval₂Hom]
