import Mathlib
open Polynomial

-- pos6: fraction-ring family — R nontrivial since K is a field (1 != 0 in K);
-- then NoZeroDivisors+Nontrivial recovers IsDomain (cosmetic-class candidate)

theorem pos6_proof : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K]
    [inst_2 : Algebra R K] [IsFractionRing R K] [NoZeroDivisors R] [IsGCDMonoid R] {p : Polynomial R},
    p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by
  intro R _ K _ _ _ hnzd hgcd p hp
  rcases subsingleton_or_nontrivial R with hs | hn
  · exfalso
    have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
    have hmap : algebraMap R K (1 : R) = algebraMap R K (0 : R) := by rw [h10]
    rw [map_one, map_zero] at hmap
    exact one_ne_zero hmap
  · haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
      have h' : a * x = a * y := h
      have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 ha
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain R := ⟨⟩
    exact Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp
