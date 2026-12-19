import PsiQ2.GeneralQ.FrontierV4
import PsiQ2.GeneralQ.Candidates
import PsiQ2.GeneralQ.GeneralIndex
import PsiQ2.GeneralQ.Frontier

/-!
# Arithmetic certificates for the `tau` frontier

The principal certificate compares `tau q` with the family-A progression value
at index `k`.  Its shifted two-variable numerator is written in nested Horner
form, as in the arbitrary-index transition certificates.
-/

namespace PsiQ2

universe u

/-- Closed single-fraction form of `tau`. -/
lemma tau_eq_closed {q : ℕ} (hqposNat : 0 < q) :
    tau q =
      (4 * (q : ℚ) ^ 4 + 11 * (q : ℚ) ^ 3 + 22 * (q : ℚ) ^ 2 + 19 * q + 6) /
        (2 * (q : ℚ) ^ 4 * ((q : ℚ) ^ 2 + 3 * q + 3)) := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqposNat
  have hqne : (q : ℚ) ≠ 0 := hqpos.ne'
  have hdennz : ((q : ℚ) ^ 2 + 3 * q + 3) ≠ 0 := by positivity
  unfold tau
  field_simp [hqne, hdennz]
  ring

/-- Positive-coefficient numerator of the family-A `tau` certificate. -/
theorem tauFamilyANumerator_pos {ss tt : ℚ}
    (hs0 : 0 ≤ ss) (ht0 : 0 ≤ tt) :
    0 < (10135014 + tt * (58872270 + tt * (155503260 + tt * (246825144 + tt * (261814224 + tt * (194983968 + tt * (104071296 + tt * (39814528 + tt * (10698496 + tt * (1922560 + tt * (207872 + tt * (10240))))))))))) + ss * (33353871 + tt * (179554904 + tt * (435927832 + tt * (629719208 + tt * (600594256 + tt * (396180544 + tt * (183745600 + tt * (59557504 + tt * (13090816 + tt * (1825792 + tt * (140288 + tt * (4096))))))))))) + ss * (47111653 + tt * (233185102 + tt * (514931004 + tt * (667800424 + tt * (562609584 + tt * (321067936 + tt * (125268672 + tt * (32819200 + tt * (5477888 + tt * (518144 + tt * (20480)))))))))) + ss * (38463736 + tt * (173548710 + tt * (344539212 + tt * (394946048 + tt * (287812400 + tt * (138018592 + tt * (43418368 + tt * (8597504 + tt * (964608 + tt * (46080))))))))) + ss * (20393116 + tt * (83053532 + tt * (146163536 + tt * (145224680 + tt * (89047120 + tt * (34449856 + tt * (8188544 + tt * (1088256 + tt * (61440)))))))) + ss * (7423124 + tt * (26965740 + tt * (41320124 + tt * (34659768 + tt * (17187520 + tt * (5032832 + tt * (803712 + tt * (53760))))))) + ss * (1901671 + tt * (6071670 + tt * (7906852 + tt * (5389888 + tt * (2030336 + tt * (400512 + tt * (32256)))))) + ss * (344013 + tt * (947206 + tt * (1012240 + tt * (527744 + tt * (134592 + tt * (13440))))) + ss * (43176 + tt * (99934 + tt * (82892 + tt * (29544 + tt * (3840)))) + ss * (3588 + tt * (6732 + tt * (3908 + tt * (720))) + ss * (178 + tt * (256 + tt * (80)) + ss * (4 + tt * (4))))))))))))) := by
  positivity

/-- The uniform two-variable family-A certificate, written in Horner form. -/
theorem tauFamilyA_fraction_identity (ss tt kk x : ℚ)
    (hkcast : kk = tt + 1)
    (hqcast : x = 2 * (tt + 1) + 2 + ss)
    (hkpos : 0 < kk) (hxpos : 0 < x) :
    (4 * kk ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) -
      (4 * x ^ 4 + 11 * x ^ 3 + 22 * x ^ 2 + 19 * x + 6) /
        (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) =
      (10135014 + tt * (58872270 + tt * (155503260 + tt * (246825144 + tt * (261814224 + tt * (194983968 + tt * (104071296 + tt * (39814528 + tt * (10698496 + tt * (1922560 + tt * (207872 + tt * (10240))))))))))) + ss * (33353871 + tt * (179554904 + tt * (435927832 + tt * (629719208 + tt * (600594256 + tt * (396180544 + tt * (183745600 + tt * (59557504 + tt * (13090816 + tt * (1825792 + tt * (140288 + tt * (4096))))))))))) + ss * (47111653 + tt * (233185102 + tt * (514931004 + tt * (667800424 + tt * (562609584 + tt * (321067936 + tt * (125268672 + tt * (32819200 + tt * (5477888 + tt * (518144 + tt * (20480)))))))))) + ss * (38463736 + tt * (173548710 + tt * (344539212 + tt * (394946048 + tt * (287812400 + tt * (138018592 + tt * (43418368 + tt * (8597504 + tt * (964608 + tt * (46080))))))))) + ss * (20393116 + tt * (83053532 + tt * (146163536 + tt * (145224680 + tt * (89047120 + tt * (34449856 + tt * (8188544 + tt * (1088256 + tt * (61440)))))))) + ss * (7423124 + tt * (26965740 + tt * (41320124 + tt * (34659768 + tt * (17187520 + tt * (5032832 + tt * (803712 + tt * (53760))))))) + ss * (1901671 + tt * (6071670 + tt * (7906852 + tt * (5389888 + tt * (2030336 + tt * (400512 + tt * (32256)))))) + ss * (344013 + tt * (947206 + tt * (1012240 + tt * (527744 + tt * (134592 + tt * (13440))))) + ss * (43176 + tt * (99934 + tt * (82892 + tt * (29544 + tt * (3840)))) + ss * (3588 + tt * (6732 + tt * (3908 + tt * (720))) + ss * (178 + tt * (256 + tt * (80)) + ss * (4 + tt * (4))))))))))))) /
        (((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) *
          (2 * x ^ 4 * (x ^ 2 + 3 * x + 3))) := by
  have hA1pos : 0 < 4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hAdenne : (4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hTdenne : 2 * x ^ 4 * (x ^ 2 + 3 * x + 3) ≠ 0 := by positivity
  rw [div_sub_div _ _ hAdenne hTdenne]
  congr 1
  rw [hkcast, hqcast]
  ring

/-- At the index condition `2k+2 ≤ q`, the family-A progression value is
strictly above `tau q`. -/
theorem tau_lt_familyA_of_index {q k : ℕ}
    (hq : q.Prime) (hk1 : 1 ≤ k) (hp : (2 * k * q + 1).Prime)
    (hqbound : 2 * k + 2 ≤ q) :
    tau q < qConfigValue q (2 * k * q + 1) := by
  rw [qConfigValue_progression_closed_form hq hp, tau_eq_closed hq.pos]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hqbound
  set kk : ℚ := (k : ℚ)
  set x : ℚ := (q : ℚ)
  set tt : ℚ := (t : ℚ)
  set ss : ℚ := (s : ℚ)
  have hkcast : kk = tt + 1 := by
    dsimp [kk, tt]
    rw [ht]
    push_cast
    ring
  have hqcast0 : x = 2 * kk + 2 + ss := by
    dsimp [x, ss, kk]
    rw [hs]
    push_cast
    ring
  have hqcast : x = 2 * (tt + 1) + 2 + ss := by
    rw [hkcast] at hqcast0
    exact hqcast0
  have ht0 : 0 ≤ tt := by
    dsimp [tt]
    exact_mod_cast Nat.zero_le t
  have hs0 : 0 ≤ ss := by
    dsimp [ss]
    exact_mod_cast Nat.zero_le s
  have hkpos : 0 < kk := by
    rw [hkcast]
    positivity
  have hxpos : 0 < x := by
    dsimp [x]
    exact_mod_cast hq.pos
  have hA1pos : 0 < 4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hAdenpos : 0 < (4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) := mul_pos hA1pos hA2pos
  have hTdenpos : 0 < 2 * x ^ 4 * (x ^ 2 + 3 * x + 3) := by positivity
  have hdenpos : 0 < ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) *
      (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) := mul_pos hAdenpos hTdenpos
  have hdiff := tauFamilyA_fraction_identity ss tt kk x hkcast hqcast hkpos hxpos
  have hnumpos := tauFamilyANumerator_pos hs0 ht0
  have hfracpos : 0 < (4 * kk ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) -
      (4 * x ^ 4 + 11 * x ^ 3 + 22 * x ^ 2 + 19 * x + 6) /
        (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  exact sub_pos.mp hfracpos


/-- The old Step 1 threshold is strictly above `tau` from `q = 8` onward. -/
theorem tau_lt_threshold {q : ℕ} (h8 : 8 ≤ q) :
    tau q < step1Threshold q := by
  have hqposNat : 0 < q := by omega
  rw [step1Threshold, tau_eq_closed hqposNat]
  set x : ℚ := (q : ℚ)
  have hx8 : (8 : ℚ) ≤ x := by
    dsimp [x]
    exact_mod_cast h8
  have hxpos : 0 < x := by linarith
  have ht0 : 0 ≤ x - 8 := by linarith
  have hnumpos : 0 < x ^ 6 - 2 * x ^ 5 - 26 * x ^ 4 - 79 * x ^ 3 -
      126 * x ^ 2 - 88 * x - 24 := by
    have hshift : x ^ 6 - 2 * x ^ 5 - 26 * x ^ 4 - 79 * x ^ 3 -
        126 * x ^ 2 - 88 * x - 24 =
        (x - 8) ^ 6 + 46 * (x - 8) ^ 5 + 854 * (x - 8) ^ 4 +
          8049 * (x - 8) ^ 3 + 39194 * (x - 8) ^ 2 +
          85128 * (x - 8) + 40872 := by ring
    rw [hshift]
    have h2 := pow_nonneg ht0 2
    have h3 := pow_nonneg ht0 3
    have h4 := pow_nonneg ht0 4
    have h5 := pow_nonneg ht0 5
    have h6 := pow_nonneg ht0 6
    nlinarith
  have hdenpos : 0 < 4 * x ^ 4 * (x + 2) * (x ^ 2 + 3 * x + 3) := by positivity
  have hdiff : (x + 3) / (4 * x * (x + 2)) -
        (4 * x ^ 4 + 11 * x ^ 3 + 22 * x ^ 2 + 19 * x + 6) /
          (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) =
      (x ^ 6 - 2 * x ^ 5 - 26 * x ^ 4 - 79 * x ^ 3 -
        126 * x ^ 2 - 88 * x - 24) /
        (4 * x ^ 4 * (x + 2) * (x ^ 2 + 3 * x + 3)) := by
    field_simp
    ring
  have hfracpos : 0 < (x + 3) / (4 * x * (x + 2)) -
      (4 * x ^ 4 + 11 * x ^ 3 + 22 * x ^ 2 + 19 * x + 6) /
        (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  exact sub_pos.mp hfracpos

/-- The index condition on the least prime congruent to one modulo `q`. -/
def IC (q : ℕ) : Prop :=
  2 * primeIndex q + 2 ≤ q

/-- One explicit small progression prime certifies `IC`, since `primeIndex` is
the least positive progression multiplier. -/
theorem ic_of_progression_witness {q j : ℕ} (hq0 : q ≠ 0) (hj : 0 < j)
    (hp : (2 * q * j + 1).Prime) (hjbound : 2 * j + 2 ≤ q) : IC q := by
  unfold IC
  have hle : primeIndex q ≤ j := primeIndex_le_of_prime hq0 hj hp
  omega

/-- Under `IC`, the least family-A configuration already beats `tau`. -/
theorem tau_lt_configMax_of_IC {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hc : IsConfigMax q c) (hic : IC q) :
    tau q < c := by
  let k : ℕ := primeIndex q
  have hq0 : q ≠ 0 := hq.ne_zero
  have hk1 : 1 ≤ k := by
    dsimp [k]
    exact primeIndex_pos hq0
  have hpA : (2 * k * q + 1).Prime := by
    dsimp [k]
    have hcomm : 2 * primeIndex q * q + 1 = 2 * q * primeIndex q + 1 := by ring
    rw [hcomm]
    exact primeIndex_prime hq0
  have hlt : tau q < qConfigValue q (2 * k * q + 1) :=
    tau_lt_familyA_of_index hq hk1 hpA hic
  have hdvd : q ∣ 2 * k * q + 1 - 1 := by
    use 2 * k
    rw [Nat.add_sub_cancel]
    ring
  have hconf : IsGeneralQConfigurationValue q (qConfigValue q (2 * k * q + 1)) :=
    Or.inl ⟨2 * k * q + 1, hpA, hdvd, rfl⟩
  have hle : qConfigValue q (2 * k * q + 1) ≤ c := hc.2 _ hconf
  exact hlt.trans_le hle

/-- The sharp theorem under the index condition `IC`. -/
theorem generalQ_sharp_of_IC (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
    (hic : IC q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  have htau : tau q < c := tau_lt_configMax_of_IC hq hc hic
  exact generalQ_sharp_of_tau q hq h5 c hc htau G

/-- The sharp theorem under either the old numerical frontier `NT` or the new
index condition `IC`. -/
theorem generalQ_sharp_of_NT_or_IC (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hcond : NT q ∨ IC q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  have htau : tau q < c := by
    rcases hcond with hnt | hic
    · have hT : step1Threshold q < c :=
        (configMax_gt_threshold_iff hq h11 hc).mpr hnt
      exact (tau_lt_threshold (by omega)).trans hT
    · exact tau_lt_configMax_of_IC hq hc hic
  exact generalQ_sharp_of_tau q hq (by omega) c hc htau G

end PsiQ2
