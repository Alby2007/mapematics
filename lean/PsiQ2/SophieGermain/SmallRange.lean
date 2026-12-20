import PsiQ2.SophieGermain.Conjecture
import Mathlib.Tactic

/-!
Elementary counting bounds for the Sophie Germain prime counting function.

These are used for small `x`, where the sieve bound is not competitive.
They are upper bounds only.
-/

namespace PsiQ2

/-- The number of `n ≤ x` whose residue modulo `m` lies in `S`. -/
theorem card_filter_mod_mem_le (x m : ℕ) (S : Finset ℕ) :
    ((Finset.Icc 0 x).filter fun n => n % m ∈ S).card ≤ (x / m + 1) * S.card := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.Icc 0 x).filter fun n => n % m ∈ S)
    (t := Finset.range (x / m + 1) ×ˢ S) (fun n => (n / m, n % m))
    (by
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
        Finset.mem_coe]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), hn.2⟩)
    (by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, hab.1, hab.2])
  simpa [Finset.card_product, mul_comm] using h

/-- Every Sophie Germain prime lies in the exceptional set `E` or in one of the
residue classes `S` modulo `m`; this bounds `piSG`. -/
theorem piSG_le_card_add (x m : ℕ) (E S : Finset ℕ)
    (h : ∀ n, IsSophieGermain n → n ∈ E ∨ n % m ∈ S) :
    piSG x ≤ E.card + (x / m + 1) * S.card := by
  unfold piSG
  calc
    ((Finset.Icc 0 x).filter IsSophieGermain).card
        ≤ (E ∪ (Finset.Icc 0 x).filter fun n => n % m ∈ S).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_filter] at hn
          rcases h n hn.2 with h1 | h1
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn.1, h1⟩)
    _ ≤ E.card + ((Finset.Icc 0 x).filter fun n => n % m ∈ S).card :=
        Finset.card_union_le _ _
    _ ≤ E.card + (x / m + 1) * S.card :=
        Nat.add_le_add_left (card_filter_mod_mem_le x m S) _

private theorem sg_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hlt : n ≠ p) :
    ¬ p ∣ n := fun h => hlt ((Nat.prime_dvd_prime_iff_eq hp hn).1 h).symm

private theorem sg_not_dvd_two_mul_add_one {p n : ℕ} (hp : p.Prime) (hn : (2 * n + 1).Prime)
    (hlt : 2 * n + 1 ≠ p) : ¬ p ∣ 2 * n + 1 :=
  fun h => hlt ((Nat.prime_dvd_prime_iff_eq hp hn).1 h).symm

/-- A Sophie Germain prime is `2` or odd. -/
theorem piSG_nat_le_half (x : ℕ) : 2 * piSG x ≤ x + 4 := by
  have h := piSG_le_card_add x 2 {2} {1} (by
    intro n hn
    obtain ⟨hn, _⟩ := hn
    by_cases h2 : n = 2
    · simp [h2]
    · have := sg_not_dvd Nat.prime_two hn h2
      right
      simp only [Finset.mem_singleton]
      omega)
  simp only [Finset.card_singleton] at h
  omega

/-- A Sophie Germain prime above `3` is congruent to `5` modulo `6`. -/
theorem piSG_nat_le_sixth (x : ℕ) : 6 * piSG x ≤ x + 18 := by
  have h := piSG_le_card_add x 6 {2, 3} {5} (by
    intro n hn
    obtain ⟨hn, hm⟩ := hn
    by_cases h2 : n = 2
    · simp [h2]
    by_cases h3 : n = 3
    · simp [h3]
    have a := sg_not_dvd Nat.prime_two hn h2
    have b := sg_not_dvd Nat.prime_three hn h3
    have hn2 := hn.two_le
    have c := sg_not_dvd_two_mul_add_one Nat.prime_three hm (by omega)
    right
    simp only [Finset.mem_singleton]
    have := Nat.mod_lt n (by norm_num : 6 > 0)
    interval_cases h : n % 6 <;> omega)
  have hE : ({2, 3} : Finset ℕ).card = 2 := by decide
  simp only [Finset.card_singleton, hE] at h
  omega

/-- A Sophie Germain prime above `5` is congruent to `11`, `23` or `29` modulo `30`. -/
theorem piSG_nat_le_tenth (x : ℕ) : 10 * piSG x ≤ x + 60 := by
  have h := piSG_le_card_add x 30 {2, 3, 5} {11, 23, 29} (by
    intro n hn
    obtain ⟨hn, hm⟩ := hn
    by_cases h2 : n = 2
    · simp [h2]
    by_cases h3 : n = 3
    · simp [h3]
    by_cases h5 : n = 5
    · simp [h5]
    have a := sg_not_dvd Nat.prime_two hn h2
    have b := sg_not_dvd Nat.prime_three hn h3
    have b' := sg_not_dvd Nat.prime_five hn h5
    have hn2 := hn.two_le
    have c := sg_not_dvd_two_mul_add_one Nat.prime_three hm (by omega)
    have d := sg_not_dvd_two_mul_add_one Nat.prime_five hm (by omega)
    right
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have := Nat.mod_lt n (by norm_num : 30 > 0)
    interval_cases h : n % 30 <;> omega)
  have hE : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hS : ({11, 23, 29} : Finset ℕ).card = 3 := by decide
  simp only [hE, hS] at h
  omega

/-- `π_SG(x) ≤ x/2 + 2`. -/
theorem piSG_le_half_add (x : ℕ) : (piSG x : ℝ) ≤ (x : ℝ) / 2 + 2 := by
  have h : (2 : ℝ) * piSG x ≤ x + 4 := by exact_mod_cast piSG_nat_le_half x
  linarith

/-- `π_SG(x) ≤ x/6 + 3`. -/
theorem piSG_le_sixth_add (x : ℕ) : (piSG x : ℝ) ≤ (x : ℝ) / 6 + 3 := by
  have h : (6 : ℝ) * piSG x ≤ x + 18 := by exact_mod_cast piSG_nat_le_sixth x
  linarith

/-- `π_SG(x) ≤ x/10 + 6`. -/
theorem piSG_le_tenth_add (x : ℕ) : (piSG x : ℝ) ≤ (x : ℝ) / 10 + 6 := by
  have h : (10 : ℝ) * piSG x ≤ x + 60 := by exact_mod_cast piSG_nat_le_tenth x
  linarith

end PsiQ2
