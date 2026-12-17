import Mathlib
open Polynomial

-- pos11: K is the fraction ring of domain R, hence a field — cosmetic per brief warning

theorem pos11_proof : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K]
    [inst_2 : Algebra R K] [IsFractionRing R K] [IsDomain R] [IsGCDMonoid R] {p : Polynomial R},
    p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by
  intro R _ K _ _ _ hfrac hdR hgcd p hp
  letI : Field K := IsFractionRing.toField R
  exact Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp
