import Mathlib
open Polynomial

-- pos20 probe: does the original two-line proof transfer verbatim to domain K?

theorem pos20_proof : ∀ {K : Type u_2} [inst : CommRing K] [IsDomain K] {R : Type u_3} [inst_1 : CommRing R]
    [IsDomain R] {μ : R} {n : ℕ} [inst_3 : Algebra K R],
    IsPrimitiveRoot μ n → Irreducible (Polynomial.cyclotomic n K) → ∀ [NeZero (n : K)],
    Polynomial.cyclotomic n K = minpoly K μ := by
  intro K _ _ R _ _ μ n _ hμ hirr hne
  have := NeZero.of_faithfulSMul K R n
  refine minpoly.eq_of_irreducible_of_monic hirr ?_ (Polynomial.cyclotomic.monic n K)
  rwa [aeval_def, eval₂_eq_eval_map, Polynomial.map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
