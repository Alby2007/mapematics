import PsiQ2.GeneralQ.TiesComplete

/-!
# Three-adic cross-family tie constraints

The Sophie Germain non-tie theorem uses the exact valuation `-2` of the
`(ℓ, 2ℓ+1)` curve.  For arbitrary family-B configurations the exact valuation
varies, but the same mod-3 classification still shows that it is never `-1`.
Consequently family-A configurations in the congruence class `q ≡ p ≡ 2 mod 3`,
whose valuation is exactly `-1`, cannot tie any family-B configuration.
-/

namespace PsiQ2

lemma prime_mod_three_eq_one_or_two {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) :
    x % 3 = 1 ∨ x % 3 = 2 := by
  have hnot0 : x % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ x := Nat.dvd_of_mod_eq_zero h0
    have hdiv := (Nat.Prime.dvd_iff_eq hx (by norm_num : 3 ≠ 1)).mp hdvd
    omega
  have hlt : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  omega

lemma zmod3_cast_eq_one_of_mod_one {x : ℕ} (hx : x % 3 = 1) :
    (x : ZMod 3) = 1 :=
  (ZMod.natCast_eq_natCast_iff' x 1 3).mpr (by simpa using hx)

lemma zmod3_cast_eq_two_of_mod_two {x : ℕ} (hx : x % 3 = 2) :
    (x : ZMod 3) = 2 :=
  (ZMod.natCast_eq_natCast_iff' x 2 3).mpr (by simpa using hx)

lemma zmod3_cast_pred {p : ℕ} (hp : 0 < p) :
    ((p - 1 : ℕ) : ZMod 3) = (p : ZMod 3) - 1 := by
  have hsum : p - 1 + 3 = p + 2 := by omega
  have h := congrArg (fun n : ℕ => (n : ZMod 3)) hsum
  simp only [Nat.cast_add] at h
  norm_num at h
  have h3 : (3 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3)
  rw [h3, add_zero] at h
  rw [h]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  ring

lemma familyBNumerator_zmod3_cast (ℓ p : ℕ) (hp : 0 < p) :
    (familyBNumerator ℓ p : ZMod 3) =
      (p : ZMod 3) * ((ℓ : ZMod 3)^2 - ℓ + 1) +
        ((p : ZMod 3) - 1)^2 := by
  unfold familyBNumerator
  rw [Nat.cast_add, Nat.cast_mul, phi6Nat_zmod3_cast ℓ, Nat.cast_pow,
    zmod3_cast_pred hp]

lemma three_dvd_familyBNumerator_of_mod_one_two {ℓ p : ℕ}
    (hp0 : 0 < p) (hℓ : ℓ % 3 = 1) (hp : p % 3 = 2) :
    3 ∣ familyBNumerator ℓ p := by
  have hz : (familyBNumerator ℓ p : ZMod 3) = 0 := by
    rw [familyBNumerator_zmod3_cast ℓ p hp0,
      zmod3_cast_eq_one_of_mod_one hℓ, zmod3_cast_eq_two_of_mod_two hp]
    decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

lemma three_dvd_familyBNumerator_of_mod_two_one {ℓ p : ℕ}
    (hp0 : 0 < p) (hℓ : ℓ % 3 = 2) (hp : p % 3 = 1) :
    3 ∣ familyBNumerator ℓ p := by
  have hz : (familyBNumerator ℓ p : ZMod 3) = 0 := by
    rw [familyBNumerator_zmod3_cast ℓ p hp0,
      zmod3_cast_eq_two_of_mod_two hℓ, zmod3_cast_eq_one_of_mod_one hp]
    decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

lemma not_three_dvd_familyBNumerator_of_mod_one_one {ℓ p : ℕ}
    (hp0 : 0 < p) (hℓ : ℓ % 3 = 1) (hp : p % 3 = 1) :
    ¬ 3 ∣ familyBNumerator ℓ p := by
  intro hd
  have hz : (familyBNumerator ℓ p : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [familyBNumerator_zmod3_cast ℓ p hp0,
    zmod3_cast_eq_one_of_mod_one hℓ, zmod3_cast_eq_one_of_mod_one hp] at hz
  have hne : (1 : ZMod 3) * ((1 : ZMod 3)^2 - 1 + 1) +
      ((1 : ZMod 3) - 1)^2 ≠ 0 := by decide
  exact hne hz

lemma not_three_dvd_familyBNumerator_of_mod_two_two {ℓ p : ℕ}
    (hp0 : 0 < p) (hℓ : ℓ % 3 = 2) (hp : p % 3 = 2) :
    ¬ 3 ∣ familyBNumerator ℓ p := by
  intro hd
  have hz : (familyBNumerator ℓ p : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [familyBNumerator_zmod3_cast ℓ p hp0,
    zmod3_cast_eq_two_of_mod_two hℓ, zmod3_cast_eq_two_of_mod_two hp] at hz
  have hne : (2 : ZMod 3) * ((2 : ZMod 3)^2 - 2 + 1) +
      ((2 : ZMod 3) - 1)^2 ≠ 0 := by decide
  exact hne hz

lemma not_three_dvd_phi6Nat_of_mod_one {x : ℕ} (hx : x % 3 = 1) :
    ¬ 3 ∣ phi6Nat x := by
  intro hd
  have hz : (phi6Nat x : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [phi6Nat_zmod3_cast x, zmod3_cast_eq_one_of_mod_one hx] at hz
  have hne : (1 : ZMod 3)^2 - 1 + 1 ≠ 0 := by decide
  exact hne hz

lemma multiplicity_three_phi6Nat_eq_zero_of_mod_one {x : ℕ} (hx : x % 3 = 1) :
    multiplicity 3 (phi6Nat x) = 0 :=
  multiplicity_eq_zero_of_not_dvd (not_three_dvd_phi6Nat_of_mod_one hx)

lemma multiplicity_three_familyBDenominator_eq_zero_of_mod_one_one {ℓ p : ℕ}
    (hℓ : ℓ % 3 = 1) (hp : p % 3 = 1) :
    multiplicity 3 (familyBDenominator ℓ p) = 0 := by
  unfold familyBDenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi6Nat_pos ℓ)) (ne_of_gt (phi6Nat_pos p)),
    multiplicity_three_phi6Nat_eq_zero_of_mod_one hℓ,
    multiplicity_three_phi6Nat_eq_zero_of_mod_one hp]

lemma multiplicity_three_familyBDenominator_eq_one_of_mod_one_two {ℓ p : ℕ}
    (hℓ : ℓ % 3 = 1) (hp : p % 3 = 2) :
    multiplicity 3 (familyBDenominator ℓ p) = 1 := by
  unfold familyBDenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi6Nat_pos ℓ)) (ne_of_gt (phi6Nat_pos p)),
    multiplicity_three_phi6Nat_eq_zero_of_mod_one hℓ,
    multiplicity_three_phi6Nat_eq_one hp]

lemma multiplicity_three_familyBDenominator_eq_one_of_mod_two_one {ℓ p : ℕ}
    (hℓ : ℓ % 3 = 2) (hp : p % 3 = 1) :
    multiplicity 3 (familyBDenominator ℓ p) = 1 := by
  unfold familyBDenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi6Nat_pos ℓ)) (ne_of_gt (phi6Nat_pos p)),
    multiplicity_three_phi6Nat_eq_one hℓ,
    multiplicity_three_phi6Nat_eq_zero_of_mod_one hp]

lemma multiplicity_three_familyBDenominator_eq_two_of_mod_two_two {ℓ p : ℕ}
    (hℓ : ℓ % 3 = 2) (hp : p % 3 = 2) :
    multiplicity 3 (familyBDenominator ℓ p) = 2 := by
  unfold familyBDenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi6Nat_pos ℓ)) (ne_of_gt (phi6Nat_pos p)),
    multiplicity_three_phi6Nat_eq_one hℓ,
    multiplicity_three_phi6Nat_eq_one hp]

lemma padicValRat_three_nat_nonneg (n : ℕ) :
    0 ≤ padicValRat 3 (n : ℚ) := by
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

lemma one_le_padicValRat_three_nat_of_dvd {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) :
    1 ≤ padicValRat 3 (n : ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm : 1 ≤ multiplicity 3 n := by
    have hd1 : 3^1 ∣ n := by simpa using h3
    exact (multiplicity_dvd_iff_le hn).mp hd1
  rw [padicValRat.of_nat]
  exact_mod_cast hm

lemma padicValRat_three_nat_eq_zero_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    padicValRat 3 (n : ℚ) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h3]
  norm_num

lemma padicValRat_three_nat_eq_of_multiplicity {n : ℕ} {m : ℕ}
    (hm : multiplicity 3 n = m) :
    padicValRat 3 (n : ℚ) = m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValRat.of_nat, hm]

/-- The three-adic valuation of an arbitrary family-B value is either `-2` or
nonnegative.  In particular it is never `-1`. -/
theorem padicValRat_three_familyB_eq_neg_two_or_nonneg {ℓ p : ℕ}
    (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    padicValRat 3 (sgConfigValue ℓ p) = -2 ∨
      0 ≤ padicValRat 3 (sgConfigValue ℓ p) := by
  have hn0nat : familyBNumerator ℓ p ≠ 0 := ne_of_gt (familyBNumerator_pos hp.pos)
  have hd0nat : familyBDenominator ℓ p ≠ 0 := ne_of_gt (familyBDenominator_pos ℓ p)
  have hn0 : (familyBNumerator ℓ p : ℚ) ≠ 0 := by exact_mod_cast hn0nat
  have hd0 : (familyBDenominator ℓ p : ℚ) ≠ 0 := by exact_mod_cast hd0nat
  rw [sgConfigValue_nat_fraction hℓ hp, padicValRat.div hn0 hd0]
  have hℓcases := prime_mod_three_eq_one_or_two hℓ hℓ5
  have hpcases := prime_mod_three_eq_one_or_two hp hp5
  rcases hℓcases with hℓ1 | hℓ2 <;> rcases hpcases with hp1 | hp2
  · right
    have hnum : padicValRat 3 (familyBNumerator ℓ p : ℚ) = 0 :=
      padicValRat_three_nat_eq_zero_of_not_dvd
        (not_three_dvd_familyBNumerator_of_mod_one_one hp.pos hℓ1 hp1)
    have hden : padicValRat 3 (familyBDenominator ℓ p : ℚ) = 0 :=
      padicValRat_three_nat_eq_of_multiplicity
        (multiplicity_three_familyBDenominator_eq_zero_of_mod_one_one hℓ1 hp1)
    rw [hnum, hden]
    norm_num
  · right
    have hnumge : 1 ≤ padicValRat 3 (familyBNumerator ℓ p : ℚ) :=
      one_le_padicValRat_three_nat_of_dvd hn0nat
        (three_dvd_familyBNumerator_of_mod_one_two hp.pos hℓ1 hp2)
    have hden : padicValRat 3 (familyBDenominator ℓ p : ℚ) = 1 :=
      padicValRat_three_nat_eq_of_multiplicity
        (multiplicity_three_familyBDenominator_eq_one_of_mod_one_two hℓ1 hp2)
    rw [hden]
    omega
  · right
    have hnumge : 1 ≤ padicValRat 3 (familyBNumerator ℓ p : ℚ) :=
      one_le_padicValRat_three_nat_of_dvd hn0nat
        (three_dvd_familyBNumerator_of_mod_two_one hp.pos hℓ2 hp1)
    have hden : padicValRat 3 (familyBDenominator ℓ p : ℚ) = 1 :=
      padicValRat_three_nat_eq_of_multiplicity
        (multiplicity_three_familyBDenominator_eq_one_of_mod_two_one hℓ2 hp1)
    rw [hden]
    omega
  · left
    have hnum : padicValRat 3 (familyBNumerator ℓ p : ℚ) = 0 :=
      padicValRat_three_nat_eq_zero_of_not_dvd
        (not_three_dvd_familyBNumerator_of_mod_two_two hp.pos hℓ2 hp2)
    have hden : padicValRat 3 (familyBDenominator ℓ p : ℚ) = 2 :=
      padicValRat_three_nat_eq_of_multiplicity
        (multiplicity_three_familyBDenominator_eq_two_of_mod_two_two hℓ2 hp2)
    rw [hnum, hden]
    norm_num

lemma not_three_dvd_prime_of_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ 3 ∣ p := by
  intro h3
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
  omega

lemma not_three_dvd_familyANumerator_of_q_mod_two {q p : ℕ}
    (hq : q % 3 = 2) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ 3 ∣ familyANumerator q p := by
  intro hd
  unfold familyANumerator at hd
  have hphi6 : 3 ∣ phi6Nat q := three_dvd_phi6Nat_of_mod_three hq
  have hsecond : 3 ∣ (p - 1)^2 * phi6Nat q := dvd_mul_of_dvd_right hphi6 _
  have hfirst : 3 ∣ p * phi10Nat q := (Nat.dvd_add_iff_left hsecond).mpr hd
  rcases Nat.prime_three.dvd_mul.mp hfirst with hp3 | hphi10
  · exact not_three_dvd_prime_of_ge_five hp hp5 hp3
  · exact not_three_dvd_phi10Nat q hphi10

lemma multiplicity_three_familyADenominator_eq_one_of_mod_two {q p : ℕ}
    (hp : p % 3 = 2) :
    multiplicity 3 (familyADenominator q p) = 1 := by
  unfold familyADenominator
  rw [Nat.multiplicity_mul (ne_of_gt (phi10Nat_pos q)) (ne_of_gt (phi6Nat_pos p)),
    multiplicity_three_phi10Nat_eq_zero q,
    multiplicity_three_phi6Nat_eq_one hp]

/-- If `q ≡ p ≡ 2 mod 3`, the family-A value has three-adic valuation exactly
`-1`. -/
theorem padicValRat_three_familyA_eq_neg_one_of_mod_two {q p : ℕ}
    (hq : q.Prime) (hqmod : q % 3 = 2)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpmod : p % 3 = 2) :
    padicValRat 3 (qConfigValue q p) = -1 := by
  have hn0nat : familyANumerator q p ≠ 0 := ne_of_gt (familyANumerator_pos hp.pos)
  have hd0nat : familyADenominator q p ≠ 0 := ne_of_gt (familyADenominator_pos q p)
  have hn0 : (familyANumerator q p : ℚ) ≠ 0 := by exact_mod_cast hn0nat
  have hd0 : (familyADenominator q p : ℚ) ≠ 0 := by exact_mod_cast hd0nat
  have hnum : padicValRat 3 (familyANumerator q p : ℚ) = 0 :=
    padicValRat_three_nat_eq_zero_of_not_dvd
      (not_three_dvd_familyANumerator_of_q_mod_two hqmod hp hp5)
  have hden : padicValRat 3 (familyADenominator q p : ℚ) = 1 :=
    padicValRat_three_nat_eq_of_multiplicity
      (multiplicity_three_familyADenominator_eq_one_of_mod_two hpmod)
  rw [qConfigValue_nat_fraction hq hp, padicValRat.div hn0 hd0, hnum, hden]
  norm_num

/-- A three-adic cross-family separation: when `q ≡ p ≡ 2 mod 3`, the
family-A value cannot equal any family-B value. -/
theorem familyA_ne_familyB_of_mod_two_three_adic {q p ℓ p' : ℕ}
    (hq : q.Prime) (hqmod : q % 3 = 2)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpmod : p % 3 = 2)
    (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ)
    (hp' : p'.Prime) (hp'5 : 5 ≤ p') :
    qConfigValue q p ≠ sgConfigValue ℓ p' := by
  intro h
  have hA := padicValRat_three_familyA_eq_neg_one_of_mod_two hq hqmod hp hp5 hpmod
  have hB := padicValRat_three_familyB_eq_neg_two_or_nonneg hℓ hℓ5 hp' hp'5
  have hv := congrArg (padicValRat 3) h
  rw [hA] at hv
  rcases hB with hB2 | hBnonneg
  · omega
  · omega



/-! ### Deficit identities for cross-family ties -/

lemma one_sub_qConfigValue_eq {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    1 - qConfigValue q p =
      ((q^3 * (q-1) * (p-1)^2 : ℕ) : ℚ) / (familyADenominator q p : ℚ) := by
  have hdiff : (familyADenominator q p : ℚ) - (familyANumerator q p : ℚ) =
      ((q^3 * (q-1) * (p-1)^2 : ℕ) : ℚ) := by
    rw [familyANumerator_cast hq hp, familyADenominator_cast hq hp]
    have hq1 : 1 ≤ q := hq.pos
    have hp1 : 1 ≤ p := hp.pos
    have hcastq : ((q - 1 : ℕ) : ℚ) = (q:ℚ) - 1 := Nat.cast_sub hq1
    have hcastp : ((p - 1 : ℕ) : ℚ) = (p:ℚ) - 1 := Nat.cast_sub hp1
    have hsqcast : (((p - 1)^2 : ℕ) : ℚ) = ((p:ℚ) - 1)^2 := by
      rw [Nat.cast_pow, hcastp]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hcastq, hsqcast]
    ring
  have hDne : (familyADenominator q p : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (familyADenominator_pos q p))
  rw [qConfigValue_nat_fraction hq hp]
  have hsubdiv : ((familyADenominator q p : ℚ) - (familyANumerator q p : ℚ)) /
        (familyADenominator q p : ℚ) =
      (familyADenominator q p : ℚ) / (familyADenominator q p : ℚ) -
        (familyANumerator q p : ℚ) / (familyADenominator q p : ℚ) :=
    sub_div _ _ _
  rw [div_self hDne] at hsubdiv
  rw [← hsubdiv, hdiff]

lemma one_sub_sgConfigValue_eq {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) :
    1 - sgConfigValue ℓ p =
      ((ℓ * (ℓ-1) * (p-1)^2 : ℕ) : ℚ) / (familyBDenominator ℓ p : ℚ) := by
  have hdiff : (familyBDenominator ℓ p : ℚ) - (familyBNumerator ℓ p : ℚ) =
      ((ℓ * (ℓ-1) * (p-1)^2 : ℕ) : ℚ) := by
    rw [familyBNumerator_cast hℓ hp, familyBDenominator_cast hℓ hp]
    have hℓ1 : 1 ≤ ℓ := hℓ.pos
    have hp1 : 1 ≤ p := hp.pos
    have hcastl : ((ℓ - 1 : ℕ) : ℚ) = (ℓ:ℚ) - 1 := Nat.cast_sub hℓ1
    have hcastp : ((p - 1 : ℕ) : ℚ) = (p:ℚ) - 1 := Nat.cast_sub hp1
    have hsqcast : (((p - 1)^2 : ℕ) : ℚ) = ((p:ℚ) - 1)^2 := by
      rw [Nat.cast_pow, hcastp]
    rw [Nat.cast_mul, Nat.cast_mul, hcastl, hsqcast]
    ring
  have hDne : (familyBDenominator ℓ p : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (familyBDenominator_pos ℓ p))
  rw [sgConfigValue_nat_fraction hℓ hp]
  have hsubdiv : ((familyBDenominator ℓ p : ℚ) - (familyBNumerator ℓ p : ℚ)) /
        (familyBDenominator ℓ p : ℚ) =
      (familyBDenominator ℓ p : ℚ) / (familyBDenominator ℓ p : ℚ) -
        (familyBNumerator ℓ p : ℚ) / (familyBDenominator ℓ p : ℚ) :=
    sub_div _ _ _
  rw [div_self hDne] at hsubdiv
  rw [← hsubdiv, hdiff]

lemma familyA_eq_familyB_imp_cross_mul {q p ℓ p' : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hℓ : ℓ.Prime) (hp' : p'.Prime)
    (h : qConfigValue q p = sgConfigValue ℓ p') :
    q^3 * (q-1) * (p-1)^2 * familyBDenominator ℓ p' =
      ℓ * (ℓ-1) * (p'-1)^2 * familyADenominator q p := by
  have hd := congrArg (fun x : ℚ => 1 - x) h
  rw [one_sub_qConfigValue_eq hq hp, one_sub_sgConfigValue_eq hℓ hp'] at hd
  have hAne : (familyADenominator q p : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (familyADenominator_pos q p))
  have hBne : (familyBDenominator ℓ p' : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (familyBDenominator_pos ℓ p'))
  have hcross := (div_eq_div_iff hAne hBne).mp hd
  have hcast :
      ((q^3 * (q-1) * (p-1)^2 * familyBDenominator ℓ p' : ℕ) : ℚ) =
        ((ℓ * (ℓ-1) * (p'-1)^2 * familyADenominator q p : ℕ) : ℚ) := by
    simpa [Nat.cast_mul] using hcross
  exact Nat.cast_injective hcast


lemma zmod_cast_eq_one_of_dvd_pred {q p : ℕ} (hp : 0 < p)
    (hdiv : q ∣ p - 1) : (p : ZMod q) = 1 := by
  obtain ⟨a, ha⟩ := hdiv
  have hpeq : p = q * a + 1 := by omega
  rw [hpeq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  ring

lemma not_dvd_phi6Nat_of_dvd_pred {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hdiv : q ∣ p - 1) :
    ¬ q ∣ phi6Nat p := by
  intro hd
  have hz : (phi6Nat p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [phi6Nat_zmod_cast_general p q,
    zmod_cast_eq_one_of_dvd_pred hp.pos hdiv] at hz
  ring_nf at hz
  have hq1dvd : q ∣ 1 := by
    apply (ZMod.natCast_eq_zero_iff 1 q).mp
    simpa using hz
  have hqle : q ≤ 1 := Nat.le_of_dvd (by norm_num) hq1dvd
  have hqge : 2 ≤ q := hq.two_le
  omega

lemma not_dvd_phi10Nat_self {q : ℕ} (hq : q.Prime) :
    ¬ q ∣ phi10Nat q := by
  intro hd
  have hz : (phi10Nat q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [phi10Nat_zmod_cast_general q q, ZMod.natCast_self] at hz
  ring_nf at hz
  have hq1dvd : q ∣ 1 := by
    apply (ZMod.natCast_eq_zero_iff 1 q).mp
    simpa using hz
  have hqle : q ≤ 1 := Nat.le_of_dvd (by norm_num) hq1dvd
  have hqge : 2 ≤ q := hq.two_le
  omega

lemma pow_five_dvd_square_imp_pow_three_dvd {q x : ℕ}
    (hq : q.Prime) (hx : x ≠ 0) (h : q^5 ∣ x^2) : q^3 ∣ x := by
  have hfact : Fact q.Prime := ⟨hq⟩
  have hle5 : 5 ≤ multiplicity q (x^2) := (multiplicity_dvd_iff_le (pow_ne_zero 2 hx)).mp h
  rw [Nat.multiplicity_pow] at hle5
  have hle3 : 3 ≤ multiplicity q x := by omega
  exact (multiplicity_dvd_iff_le hx).mpr hle3

/-! ### A `q`-adic necessary condition -/

/-- If a family-A value equals a family-B value, every fifth power divisor
coming from the family-A deficit forces `q^3` to divide `p' - 1`, after the
factors coprime to `q` are removed. -/
theorem familyA_eq_familyB_imp_q_cube_dvd_pred {q p ℓ p' : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hℓ : ℓ.Prime) (hp' : p'.Prime)
    (hqp : q ∣ p - 1)
    (hqℓ : ¬ q ∣ ℓ) (hqℓm : ¬ q ∣ ℓ - 1)
    (heq : qConfigValue q p = sgConfigValue ℓ p') :
    q^3 ∣ p' - 1 := by
  have hcross := familyA_eq_familyB_imp_cross_mul hq hp hℓ hp' heq
  have hleftdvd : q^5 ∣ q^3 * (q-1) * (p-1)^2 * familyBDenominator ℓ p' := by
    obtain ⟨a, ha⟩ := hqp
    use (q - 1) * a^2 * familyBDenominator ℓ p'
    rw [ha]
    ring
  have hrightdvd : q^5 ∣ ℓ * (ℓ-1) * (p'-1)^2 * familyADenominator q p := by
    rwa [hcross] at hleftdvd
  have hqnotphi6 : ¬ q ∣ phi6Nat p := not_dvd_phi6Nat_of_dvd_pred hq hp hqp
  have hqnotphi10 : ¬ q ∣ phi10Nat q := not_dvd_phi10Nat_self hq
  have hcqphi6 : q.Coprime (phi6Nat p) := (hq.coprime_iff_not_dvd).mpr hqnotphi6
  have hcqphi10 : q.Coprime (phi10Nat q) := (hq.coprime_iff_not_dvd).mpr hqnotphi10
  have hcqden : q.Coprime (familyADenominator q p) := by
    unfold familyADenominator
    exact (Nat.coprime_mul_iff_right).mpr ⟨hcqphi10, hcqphi6⟩
  have hcden : (q^5).Coprime (familyADenominator q p) := hcqden.pow_left 5
  have hbase : q^5 ∣ ℓ * (ℓ-1) * (p'-1)^2 :=
    hcden.dvd_of_dvd_mul_right hrightdvd
  have hcqℓ : q.Coprime ℓ := (hq.coprime_iff_not_dvd).mpr hqℓ
  have hcqℓm : q.Coprime (ℓ - 1) := (hq.coprime_iff_not_dvd).mpr hqℓm
  have hcqbase : q.Coprime (ℓ * (ℓ - 1)) :=
    (Nat.coprime_mul_iff_right).mpr ⟨hcqℓ, hcqℓm⟩
  have hcbase : (q^5).Coprime (ℓ * (ℓ - 1)) := hcqbase.pow_left 5
  have hsquare : q^5 ∣ (p'-1)^2 := hcbase.dvd_of_dvd_mul_left hbase
  have hp'2 : 2 ≤ p' := hp'.two_le
  have hxne : p' - 1 ≠ 0 := by omega
  exact pow_five_dvd_square_imp_pow_three_dvd hq hxne hsquare

lemma not_dvd_pred_of_between_primes {q ℓ : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hq5 : 5 ≤ q)
    (hqlt : q < ℓ) (hlt2q : ℓ < 2*q) :
    ¬ q ∣ ℓ - 1 := by
  intro hd
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hℓodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have hpos : ℓ - 1 ≠ 0 := by omega
  have hsub_lt : ℓ - 1 < 2*q := by omega
  have heqminus : ℓ - 1 = q := Nat.eq_of_dvd_of_lt_two_mul hpos hd hsub_lt
  have hsucc : ℓ = q + 1 := by omega
  obtain ⟨a, ha⟩ := hqodd
  obtain ⟨b, hb⟩ := hℓodd
  omega

/-- In the range `q < ℓ < 2q`, a tie forces `p' - 1` to be divisible by both
`q^3` and `2ℓ`.  Hence no tie can occur before `p'` exceeds `2ℓq^3`. -/
theorem familyA_ne_familyB_of_between_and_wide_bound {q p ℓ p' : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hℓ : ℓ.Prime) (hp' : p'.Prime)
    (hq5 : 5 ≤ q) (hqp : q ∣ p - 1) (h2ℓ : 2*ℓ ∣ p' - 1)
    (hqlt : q < ℓ) (hlt2q : ℓ < 2*q)
    (hp'le : p' ≤ 2*ℓ*q^3) :
    qConfigValue q p ≠ sgConfigValue ℓ p' := by
  have hqℓ : ¬ q ∣ ℓ := by
    intro hd
    have hqe : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp hd
    omega
  have hqℓm : ¬ q ∣ ℓ - 1 :=
    not_dvd_pred_of_between_primes hq hℓ hq5 hqlt hlt2q
  intro heq
  have hcube : q^3 ∣ p' - 1 :=
    familyA_eq_familyB_imp_q_cube_dvd_pred hq hp hℓ hp' hqp hqℓ hqℓm heq
  have hcqℓ : q.Coprime ℓ := (hq.coprime_iff_not_dvd).mpr hqℓ
  have hnq2 : ¬ q ∣ 2 := by
    intro hd
    have hqle2 : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hcq2 : q.Coprime 2 := (hq.coprime_iff_not_dvd).mpr hnq2
  have hcq2ℓ : q.Coprime (2*ℓ) := (Nat.coprime_mul_iff_right).mpr ⟨hcq2, hcqℓ⟩
  have hcube_cop : (q^3).Coprime (2*ℓ) := hcq2ℓ.pow_left 3
  have hproddvd : q^3 * (2*ℓ) ∣ p' - 1 :=
    hcube_cop.mul_dvd_of_dvd_of_dvd hcube h2ℓ
  have hp'2 : 2 ≤ p' := hp'.two_le
  have hprodle : q^3 * (2*ℓ) ≤ p' - 1 := Nat.le_of_dvd (by omega) hproddvd
  have hprodform : q^3 * (2*ℓ) = 2*ℓ*q^3 := by ring
  rw [hprodform] at hprodle
  omega

/-- For a family-B configuration `(ℓ, 2jℓ+1)` with `q < ℓ < 2q`, a tie with
family A is impossible unless the index `j` is at least `q^3`.  The
unrestricted tie problem remains open, but this excludes every tie whose
family-B progression index is below `q^3`. -/
theorem familyA_ne_familyB_of_between_and_index_lt_cube {q p ℓ p' j : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hℓ : ℓ.Prime) (hp' : p'.Prime)
    (hq5 : 5 ≤ q) (hqp : q ∣ p - 1)
    (hqlt : q < ℓ) (hlt2q : ℓ < 2*q)
    (hp'eq : p' = 2*j*ℓ + 1) (hj : j < q^3) :
    qConfigValue q p ≠ sgConfigValue ℓ p' := by
  have h2ℓ : 2*ℓ ∣ p' - 1 := by
    use j
    rw [hp'eq]
    have hj0 : 0 < 2*j*ℓ + 1 := by omega
    have hsub : (2*j*ℓ + 1) - 1 = 2*j*ℓ := by omega
    rw [hsub]
    ring
  have hp'le : p' ≤ 2*ℓ*q^3 := by
    have hj1 : j + 1 ≤ q^3 := Nat.succ_le_of_lt hj
    have hℓpos : 0 < ℓ := hℓ.pos
    have hstep1 : 2*ℓ*j + 1 ≤ 2*ℓ*(j+1) := by
      have hone : 1 ≤ 2*ℓ := by omega
      calc
        2*ℓ*j + 1 ≤ 2*ℓ*j + 2*ℓ := Nat.add_le_add_left hone _
        _ = 2*ℓ*(j+1) := by ring
    have hstep2 : 2*ℓ*(j+1) ≤ 2*ℓ*q^3 := Nat.mul_le_mul_left _ hj1
    rw [hp'eq]
    have hcomm : 2*j*ℓ = 2*ℓ*j := by ring
    rw [hcomm]
    exact hstep1.trans hstep2
  exact familyA_ne_familyB_of_between_and_wide_bound hq hp hℓ hp' hq5 hqp h2ℓ hqlt hlt2q hp'le


end PsiQ2
