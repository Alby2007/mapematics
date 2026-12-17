import Mathlib
open Polynomial

-- pos7: K is the fraction ring of domain R, hence a field (IsFractionRing.field);
-- cosmetic per the brief's explicit warning — resolution is mechanical

theorem pos7_proof : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [IsDomain K]
    [inst_2 : Algebra R K] [IsFractionRing R K] [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
    p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by
  intro R _ K _ _ _ hfrac hdR hgcd p q hp
  letI : Field K := IsFractionRing.field R K
  exact Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K hp
