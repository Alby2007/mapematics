import Mathlib
open Polynomial

-- pos23: pos13-pattern — R embeds in domain K via injective fraction map; recovery chain

theorem pos23_proof : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K]
    [inst_2 : Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] {p q : Polynomial R},
    p.Monic → q.Monic → Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p → q ∣ p := by
  intro R _ K _ _ _ hfrac hic p q hpm hqm hdvd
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
  exact Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map hpm hqm hdvd
