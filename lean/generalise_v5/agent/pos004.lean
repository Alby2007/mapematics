import Mathlib
open Polynomial

-- pos4: verbatim transfer — the supporting lemma is already CommRing-general

theorem pos4_proof : ∀ {K : Type u_1} [inst : CommRing K] [IsDomain K] (f : Polynomial K) {a : K},
    Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
      Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by
  intro K _ _ f a hf
  have key := divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f a
  have ⟨u, hu⟩ := hf
  rw [← key, hu, ← mul_add (X - C a) u _]
  use (u + derivative ((X - C a) * u))
