import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u} {σ : Type v} [inst : CommRing R] {S : Type u_2} [inst_1 : CommSemiring S] (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R), ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u} {σ : Type v} [inst : CommRing R] {S : Type u_2} [inst_1 : CommSemiring S] (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R), ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by
  aesop
