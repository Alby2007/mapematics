import PsiQ2.GeneralQ.ThresholdEquality

/-!
# The supersolvability threshold for `q = 3` (GT Brief 17, M9)

For `q = 3` the largest value over the competing pairs is `271 / 3647`, reached
only by the pair `(5, 3)`, that is by `C₅² ⋊ C₃`.
-/

namespace PsiQ2

universe u

/-- The order of a prime `p` modulo a prime `ℓ ≠ p` satisfies `ℓ ∣ p ^ d - 1`. -/
lemma dvd_pow_orderOf_sub_one {p ℓ : ℕ} (hp : p.Prime) :
    ℓ ∣ p ^ orderOf (p : ZMod ℓ) - 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos), ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact (pow_orderOf_eq_one _).symm

/-- **M9.** Every competing pair at `q = 3` other than `(5, 3)` has value below
`271 / 3647`. -/
theorem thresholdVal_lt_of_ne_five_three {p ℓ : ℕ} (h : IsThresholdPair 3 p ℓ)
    (hne : ¬ (p = 5 ∧ ℓ = 3)) :
    thresholdVal p (orderOf (p : ZMod ℓ)) ℓ < 271 / 3647 := by
  obtain ⟨hp, hℓ, hp3, hℓ3, hpℓ, hd⟩ := h
  have hdvd := dvd_pow_orderOf_sub_one (ℓ := ℓ) hp
  set d := orderOf (p : ZMod ℓ) with hddef
  have hle := thresholdVal_le (d := d) hp3 hℓ3
  obtain ⟨hz0, hz7⟩ := drop_pos_le hℓ3
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) with hz
  refine lt_of_le_of_lt hle ?_
  -- the bound in terms of a lower bound for `d`
  have hbound : ∀ e, e ≤ d → (1 + ((p : ℚ) - 1) * z) * (p + 1) / (p : ℚ) ^ (d + 1) ≤
      (1 + ((p : ℚ) - 1) * z) * (p + 1) / (p : ℚ) ^ (e + 1) := by
    intro e he
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
    have h2 : 0 ≤ ((p : ℚ) - 1) * z := mul_nonneg (by linarith) hz0.le
    gcongr
  have hpodd : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by norm_num)
    omega
  rcases hpodd with rfl | rfl | hp7
  · -- `p = 3`
    have hd2 : d ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      have h8 : ℓ ∣ 2 ^ 3 := hdvd
      have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h8)
      omega
    rcases Nat.lt_or_ge d 4 with h4 | h4
    · have hd3 : d = 3 := by omega
      rw [hd3] at hdvd ⊢
      have h13 : ℓ = 13 := by
        have h26 : ℓ ∣ 2 * 13 := hdvd
        rcases hℓ.dvd_mul.mp h26 with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h
          omega
        · exact (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp h
      rw [hz, h13]
      norm_num
    · refine lt_of_le_of_lt (hbound 4 h4) ?_
      push_cast
      norm_num
      linarith
  · -- `p = 5`
    have hd2 : d ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      have h24 : ℓ ∣ 2 ^ 3 * 3 := hdvd
      rcases hℓ.dvd_mul.mp h24 with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h)
        omega
      · exact hne ⟨rfl, (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h⟩
    refine lt_of_le_of_lt (hbound 3 (by omega)) ?_
    push_cast
    norm_num
    linarith
  · -- `p ≥ 7`
    refine lt_of_le_of_lt (hbound 2 hd) ?_
    have hx : (7 : ℚ) ≤ p := by exact_mod_cast hp7
    set x : ℚ := (p : ℚ)
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 + (x - 1) * z) * (x + 1) ≤ (1 + (x - 1) * (1 / 7)) * (x + 1) := by
      have : (x - 1) * z ≤ (x - 1) * (1 / 7) := mul_le_mul_of_nonneg_left hz7 (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine lt_of_le_of_lt h1 ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hx)]

/-- **The threshold for `q = 3`.** -/
theorem isThresholdMax_three : IsThresholdMax 3 (271 / 3647) := by
  have h53 : thresholdVal 5 (orderOf ((5 : ℕ) : ZMod 3)) 3 = 271 / 3647 := by
    rw [isThresholdPair_five_three.2, thresholdVal_five_two_three]
  refine ⟨⟨5, 3, isThresholdPair_five_three.1, h53⟩, fun p ℓ h => ?_⟩
  by_cases hne : p = 5 ∧ ℓ = 3
  · obtain ⟨rfl, rfl⟩ := hne
    exact h53.le
  · exact (thresholdVal_lt_of_ne_five_three h hne).le

/-- **The explicit theorem for `q = 3`.** A solvable group of odd order divisible
by `3` which is not supersolvable has `ψ′(G) ≤ 271 / 3647 = ψ′(C₅² ⋊ C₃)`, with
equality exactly for the groups `(C₅² ⋊ C₃) × C_j` with `gcd(j, 15) = 1`. -/
theorem supersolvable_threshold_three (G : Type u) [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) (hodd : ¬ 2 ∣ Fintype.card G) (h3 : 3 ∣ Fintype.card G)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ 271 / 3647 ∧ (psiRatio G = 271 / 3647 ↔ IsThresholdGroup 5 3 G) := by
  have hmin : (Fintype.card G).minFac = 3 := by
    have h1 : Fintype.card G ≠ 1 := fun h => by
      rw [h] at h3
      exact absurd h3 (by norm_num)
    refine le_antisymm (Nat.minFac_le_of_dvd (by norm_num) h3) ?_
    have h2 := (Nat.minFac_prime h1).two_le
    rcases h2.eq_or_lt with h | h
    · exact absurd (h ▸ Nat.minFac_dvd (Fintype.card G)) hodd
    · exact h
  obtain ⟨hle, hiff⟩ :=
    supersolvable_threshold Nat.prime_three isThresholdMax_three G hsol hodd hmin hns
  refine ⟨hle, hiff.trans ⟨?_, fun h => ⟨5, 3, isThresholdPair_five_three.1, ?_, h⟩⟩⟩
  · rintro ⟨p, ℓ, hpair, hval, hG⟩
    by_cases hne : p = 5 ∧ ℓ = 3
    · obtain ⟨rfl, rfl⟩ := hne
      exact hG
    · exact absurd hval (thresholdVal_lt_of_ne_five_three hpair hne).ne
  · rw [isThresholdPair_five_three.2, thresholdVal_five_two_three]

end PsiQ2
