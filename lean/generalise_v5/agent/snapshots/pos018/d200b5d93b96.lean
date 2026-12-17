import Mathlib
open Polynomial

-- pos18: verbatim transfer attempt — ingredients may already be ring-general

theorem pos18_proof : ∀ {n : ℕ} {K : Type u_2} [inst : CommRing K] [IsDomain K] {μ : K},
    IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ := by
  intro n K _ _ μ h hpos hcz
  apply minpoly.isIntegrallyClosed_dvd (h.isIntegral hpos)
  simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def, Polynomial.map_cyclotomic] using h.isRoot_cyclotomic hpos
