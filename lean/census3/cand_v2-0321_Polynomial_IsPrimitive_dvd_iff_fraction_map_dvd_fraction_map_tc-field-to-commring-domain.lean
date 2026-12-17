import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsDomain R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by
  aesop
