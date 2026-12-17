import Mathlib
open Polynomial

-- pos13: same fraction-ring family; IsIntegrallyClosed implies domain-ness for R

theorem pos13_proof : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K]
    [inst_2 : Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] {p : Polynomial R},
    p.Monic → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by
  intro R _ K _ _ _ hfrac hic p hp
  letI : Field K := IsFractionRing.toField R
  exact Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hp
