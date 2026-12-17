import Mathlib
open Polynomial

-- pos15: verbatim transfer — derivative_U_eval_one is already proven over CommRing R in mathlib;
-- the Field hypothesis in the original was simply unnecessary. Genuine generalisation candidate.

theorem pos15_proof : ∀ {𝔽 : Type u_3} [inst : CommRing 𝔽] [IsDomain 𝔽] (n : ℤ),
    3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by
  intro 𝔽 _ _ n
  exact dvd_of_mul_right_eq _ (Polynomial.Chebyshev.derivative_U_eval_one n)
