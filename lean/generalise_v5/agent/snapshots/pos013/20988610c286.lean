import Mathlib
open Polynomial

-- pos13 iter2: R embeds in domain K (fraction-ring map injective);
-- NoZeroDivisors transfers back, nontriviality from K, IsDomain recovered.

theorem pos13_proof : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K]
    [inst_2 : Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] {p : Polynomial R},
    p.Monic → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by
  intro R _ K _ _ _ hfrac hic p hp
  have hinj : Function.Injective (algebraMap R K) := IsLocalization.injective K (le_refl _)
  haveI hnt : Nontrivial R := ⟨⟨1, 0, fun h10 => by
    have hmap : algebraMap R K (1 : R) = algebraMap R K (0 : R) := by rw [h10]
    rw [map_one, map_zero] at hmap
    exact one_ne_zero hmap⟩⟩
  haveI hnzd : NoZeroDivisors R := hinj.noZeroDivisors _ (map_zero _) (map_mul _)
  haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
    have h' : a * x = a * y := h
    have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
    · exact absurd h0 ha
    · exact sub_eq_zero.mp h0⟩
  haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
  haveI : IsDomain R := ⟨⟩
  letI : Field K := IsFractionRing.toField R
  exact Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hp
