import PsiQ2.SophieGermain.SmallRange
import Mathlib.Tactic

/-!
The mod-210 small-range counting bound (Brief 40, Step 4).

Sophie Germain primes `n > 7` lie in the 15 residue classes mod 210 with `n`
odd, `n ≢ 0, 1 (mod 3)`, `n ≢ 0, 2 (mod 5)` and `n ≢ 0, 3 (mod 7)`, density
`1/14`.  The additive constant is derived by exact count; nothing here
replaces the existing small-range bounds.  Upper bounds only.
-/

namespace PsiQ2

private theorem sg_not_dvd210 {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hlt : n ≠ p) :
    ¬ p ∣ n := fun h => hlt ((Nat.prime_dvd_prime_iff_eq hp hn).1 h).symm

private theorem sg_not_dvd_two_mul_add_one210 {p n : ℕ} (hp : p.Prime) (hn : (2 * n + 1).Prime)
    (hlt : 2 * n + 1 ≠ p) : ¬ p ∣ 2 * n + 1 :=
  fun h => hlt ((Nat.prime_dvd_prime_iff_eq hp hn).1 h).symm

/-- The admissible residue classes modulo 210 for Sophie Germain primes. -/
def sgResidues210 : Finset ℕ :=
  {11, 23, 29, 41, 53, 71, 83, 89, 113, 131, 149, 173, 179, 191, 209}

/-- Refined count of `n ≤ x` in the residue classes `sgResidues210`: complete
periods contribute exactly 15 each, and the last partial period only the
residues not exceeding `x % 210`. -/
theorem card_filter_mod_two_ten_le (x : ℕ) :
    ((Finset.Icc 0 x).filter fun n => n % 210 ∈ sgResidues210).card ≤
      15 * (x / 210) +
        ((Finset.Icc 0 (x % 210)).filter fun c => c ∈ sgResidues210).card := by
  classical
  have hcard15 : sgResidues210.card = 15 := by decide
  let lastpart : Finset ℕ :=
    (Finset.Icc 0 (x % 210)).filter fun c => c ∈ sgResidues210
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.Icc 0 x).filter fun n => n % 210 ∈ sgResidues210)
    (t := (Finset.range (x / 210) ×ˢ sgResidues210) ∪ ({x / 210} ×ˢ lastpart))
    (fun n => (n / 210, n % 210))
    (by
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
      have hnle : n ≤ x := hn.1.2
      have hnS : n % 210 ∈ sgResidues210 := hn.2
      have hq : n / 210 ≤ x / 210 := Nat.div_le_div_right hnle
      rw [Finset.coe_union]
      rcases lt_or_eq_of_le hq with hqlt | hqeq
      · apply Set.mem_union_left
        rw [Finset.coe_product]
        exact ⟨by simpa using hqlt, hnS⟩
      · apply Set.mem_union_right
        rw [Finset.coe_product]
        constructor
        · simp [hqeq]
        · have hmod : n % 210 ≤ x % 210 := by
            have e1 := Nat.div_add_mod n 210
            have e2 := Nat.div_add_mod x 210
            omega
          simp only [lastpart, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
          exact ⟨⟨Nat.zero_le _, hmod⟩, hnS⟩)
    (by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      rw [← Nat.div_add_mod a 210, ← Nat.div_add_mod b 210, hab.1, hab.2])
  apply h.trans
  have hcardprod : (Finset.range (x / 210) ×ˢ sgResidues210).card = 15 * (x / 210) := by
    rw [Finset.card_product, Finset.card_range, hcard15]
    ring
  have hcardlast : ({x / 210} ×ˢ lastpart).card = lastpart.card := by
    rw [Finset.card_product, Finset.card_singleton]
    ring
  have hunion := Finset.card_union_le (Finset.range (x / 210) ×ˢ sgResidues210)
    ({x / 210} ×ˢ lastpart)
  have hlp : lastpart.card =
      ((Finset.Icc 0 (x % 210)).filter fun c => c ∈ sgResidues210).card := rfl
  omega


/-- The per-residue counting inequality: in any initial segment of a period,
`14` times the number of admissible residues is at most the length plus `23`.
Exact count; tight at `r = 89`. -/
theorem filter_two_ten_card_le (r : ℕ) (hr : r < 210) :
    14 * ((Finset.Icc 0 r).filter fun c => c ∈ sgResidues210).card ≤ r + 23 := by
  interval_cases r <;> decide

/-- The `piSG` count bound with the refined mod-210 residue count.  Parallel
to `piSG_le_card_add`, but using exact complete-period counting. -/
theorem piSG_le_card_add_two_ten (x : ℕ) (E : Finset ℕ)
    (h : ∀ n, IsSophieGermain n → n ∈ E ∨ n % 210 ∈ sgResidues210) :
    piSG x ≤ E.card + 15 * (x / 210) +
      ((Finset.Icc 0 (x % 210)).filter fun c => c ∈ sgResidues210).card := by
  unfold piSG
  have hsub : ((Finset.Icc 0 x).filter IsSophieGermain) ⊆
      E ∪ ((Finset.Icc 0 x).filter fun n => n % 210 ∈ sgResidues210) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    rcases h n hn.2 with h1 | h1
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn.1, h1⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le E ((Finset.Icc 0 x).filter fun n => n % 210 ∈ sgResidues210)
  have h3 := card_filter_mod_two_ten_le x
  omega

/-- A Sophie Germain prime is one of `2, 3, 5, 7` or lies in one of the
fifteen residue classes modulo 210: `n` odd, `n ≢ 0, 1 (mod 3)`,
`n ≢ 0, 2 (mod 5)`, `n ≢ 0, 3 (mod 7)`. -/
theorem sg_mem_residues_two_ten (n : ℕ) (hn : IsSophieGermain n) :
    n ∈ ({2, 3, 5, 7} : Finset ℕ) ∨ n % 210 ∈ sgResidues210 := by
  obtain ⟨hn, hm⟩ := hn
  by_cases h2 : n = 2
  · simp [h2]
  by_cases h3 : n = 3
  · simp [h3]
  by_cases h5 : n = 5
  · simp [h5]
  by_cases h7 : n = 7
  · simp [h7]
  have hp7 : (7 : ℕ).Prime := by norm_num
  have a := sg_not_dvd210 Nat.prime_two hn h2
  have b := sg_not_dvd210 Nat.prime_three hn h3
  have b5 := sg_not_dvd210 Nat.prime_five hn h5
  have b7 := sg_not_dvd210 hp7 hn h7
  have hn2 := hn.two_le
  have c := sg_not_dvd_two_mul_add_one210 Nat.prime_three hm (by omega)
  have d := sg_not_dvd_two_mul_add_one210 Nat.prime_five hm (by omega)
  have e := sg_not_dvd_two_mul_add_one210 hp7 hm (by omega)
  right
  simp only [sgResidues210, Finset.mem_insert, Finset.mem_singleton]
  have hlt := Nat.mod_lt n (by norm_num : 210 > 0)
  interval_cases h : n % 210 <;> omega

/-- The exact-count residue bound: `piSG x ≤ x/14 + 79/14` in integer form.
The additive constant `79/14` is the exact maximum excess `23/14` of the
admissible count over `x/14` (tight at `x ≡ 89 (mod 210)`) plus the four
exceptional primes `2, 3, 5, 7`. -/
theorem piSG_nat_le_fourteenth (x : ℕ) : 14 * piSG x ≤ x + 79 := by
  have h := piSG_le_card_add_two_ten x {2, 3, 5, 7} sg_mem_residues_two_ten
  have hE : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by decide
  have hper := filter_two_ten_card_le (x % 210) (Nat.mod_lt x (by norm_num : 210 > 0))
  have hexp := Nat.div_add_mod x 210
  omega

/-- `π_SG(x) ≤ x/14 + 79/14`: Sophie Germain primes above 7 lie in 15 of the
210 residue classes mod 210.  The constant `79/14` is derived by exact count
in `piSG_nat_le_fourteenth`. -/
theorem piSG_le_fourteenth_add (x : ℕ) : (piSG x : ℝ) ≤ (x : ℝ) / 14 + 79 / 14 := by
  have h : (14 : ℝ) * piSG x ≤ x + 79 := by exact_mod_cast piSG_nat_le_fourteenth x
  linarith

end PsiQ2
