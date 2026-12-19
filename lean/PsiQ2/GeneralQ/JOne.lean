import PsiQ2.GeneralQ.Candidates
import PsiQ2.GeneralQ.SGCondition
import PsiQ2.GeneralQ.Transition

/-!
# The strict Sophie Germain condition and domination of higher indices

When a Sophie Germain prime lies in `(q, 2q - 3]`, every higher-progression
family-B configuration (`j ≥ 2`) is strictly below the corresponding Sophie
Germain pair value.  The comparison uses the real-valued upper curve at the
smallest possible higher index `(q + 2, 4q + 9)`.
-/

namespace PsiQ2

/-- The strict form of the prime arithmetic input.  The final disjunct requires
a Sophie Germain prime in the shorter interval `(q, 2q - 3]`. -/
def SGConditionStrict (q : ℕ) : Prop :=
  (2 * q + 1).Prime ∨ (4 * q + 1).Prime ∨
    ∃ ℓ : ℕ, ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ q < ℓ ∧ ℓ ≤ 2 * q - 3

/-- The strict prime condition implies the Step-1 prime condition of Brief 25. -/
theorem SGConditionStrict.imp_sgCondition {q : ℕ} (h : SGConditionStrict q) :
    SGCondition q := by
  rcases h with h1 | h2 | hint
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨ℓ, hℓ, hpℓ, hqℓ, hle⟩ := hint
    have hlt : ℓ < 2 * q := by omega
    exact Or.inr (Or.inr ⟨ℓ, hℓ, hqℓ, hlt, hpℓ⟩)

/-- The real-valued upper curve for the smallest possible index-two family-B
pair `(x, 4x + 1)`.  No primality of `x` or `4x + 1` is required. -/
def sgJTwoCurve (x : ℚ) : ℚ :=
  (4 * x ^ 3 + 13 * x ^ 2 + 3 * x + 1) /
    ((x ^ 2 - x + 1) * (16 * x ^ 2 + 4 * x + 1))

/-- The independent `u` and cyclic-drop upper bounds combine into the index-two
upper curve. -/
lemma sg_weighted_jtwo_upper_eq_curve (q : ℕ) :
    (1 - uApprox (4 * q + 9)) * (1 / ((q : ℚ) ^ 2 + 3 * q + 3)) +
        uApprox (4 * q + 9) =
      sgJTwoCurve (((q + 2 : ℕ) : ℚ)) := by
  rw [uApprox, sgJTwoCurve]
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hcast : (((q + 2 : ℕ) : ℚ)) = (q : ℚ) + 2 := by norm_num
  rw [hcast]
  have hpcast : ((4 * q + 9 : ℕ) : ℚ) = 4 * (q : ℚ) + 9 := by norm_num
  rw [hpcast]
  set x : ℚ := (q : ℚ) with hxdef
  have hx : 0 ≤ x := by rw [hxdef]; exact hq0
  have hApos : 0 < (x : ℚ) ^ 2 + 3 * x + 3 := by nlinarith
  have hUrewrite : (4 * x + 9) ^ 2 - (4 * x + 9) + 1 =
      16 * x ^ 2 + 68 * x + 73 := by ring
  have hUpos : 0 < (4 * x + 9) ^ 2 - (4 * x + 9) + 1 := by
    rw [hUrewrite]
    positivity
  have hA : (x : ℚ) ^ 2 + 3 * x + 3 ≠ 0 := ne_of_gt hApos
  have hU : (4 * x + 9) ^ 2 - (4 * x + 9) + 1 ≠ 0 := ne_of_gt hUpos
  have hC1eq : (x + 2) ^ 2 - (x + 2) + 1 = x ^ 2 + 3 * x + 3 := by ring
  have hC2eq : 16 * (x + 2) ^ 2 + 4 * (x + 2) + 1 =
      16 * x ^ 2 + 68 * x + 73 := by ring
  have hC1pos : 0 < (x + 2) ^ 2 - (x + 2) + 1 := by
    rw [hC1eq]
    exact hApos
  have hC2pos : 0 < 16 * (x + 2) ^ 2 + 4 * (x + 2) + 1 := by
    rw [hC2eq]
    positivity
  have hC1 : (x + 2) ^ 2 - (x + 2) + 1 ≠ 0 := ne_of_gt hC1pos
  have hC2 : 16 * (x + 2) ^ 2 + 4 * (x + 2) + 1 ≠ 0 := ne_of_gt hC2pos
  have hUexpanded : 16 * x ^ 2 + 68 * x + 73 ≠ 0 := by
    have hpos : 0 < 16 * x ^ 2 + 68 * x + 73 := by positivity
    exact ne_of_gt hpos
  rw [hC1eq, hC2eq, hUrewrite]
  field_simp
  ring

/-- The real-valued `u` weight is at most one. -/
lemma uApprox_le_one {x : ℕ} (hx : 0 < x) : uApprox x ≤ 1 := by
  rw [uApprox]
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hden : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by
    nlinarith [sq_nonneg ((x : ℚ) - 1)]
  rw [div_le_one hden]
  nlinarith [sq_nonneg ((x : ℚ) - 1)]

/-- The inverse shifted quadratic weight is at most one. -/
lemma inv_q_sq_add_three_q_add_three_le_one (q : ℕ) :
    (1 : ℚ) / ((q : ℚ) ^ 2 + 3 * q + 3) ≤ 1 := by
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hden1 : (1 : ℚ) ≤ (q : ℚ) ^ 2 + 3 * q + 3 := by nlinarith
  have hdenpos : (0 : ℚ) < (q : ℚ) ^ 2 + 3 * q + 3 := by nlinarith
  exact (div_le_one hdenpos).mpr hden1

/-- Every higher-index family-B configuration is bounded above by the real
index-two curve at the smallest odd-prime modulus `q + 2`. -/
lemma sgConfigValue_le_sgJTwoCurve_of_index_ge_two {q L j : ℕ}
    (hq : q.Prime) (h5 : 5 ≤ q) (hL : L.Prime) (hqL : q < L)
    (hj : 2 ≤ j) (hp : (2 * L * j + 1).Prime) :
    sgConfigValue L (2 * L * j + 1) ≤ sgJTwoCurve (((q + 2 : ℕ) : ℚ)) := by
  have hLge : q + 2 ≤ L := add_two_le_of_odd_primes_lt hq h5 hL hqL
  have hpgeL : 4 * L + 1 ≤ 2 * L * j + 1 := by
    have hj4 : 2 * 2 ≤ 2 * j := Nat.mul_le_mul_left 2 hj
    have hm := Nat.mul_le_mul_right L hj4
    calc
      4 * L + 1 = (2 * 2) * L + 1 := by ring
      _ ≤ (2 * j) * L + 1 := Nat.add_le_add_right hm 1
      _ = 2 * L * j + 1 := by ring
  have hpge : 4 * (q + 2) + 1 ≤ 2 * L * j + 1 := by
    have hL4 : 4 * (q + 2) ≤ 4 * L := Nat.mul_le_mul_left 4 hLge
    omega
  have hpge' : 4 * q + 9 ≤ 2 * L * j + 1 := by
    omega
  have hu : u (2 * L * j + 1) 1 ≤ uApprox (4 * q + 9) := by
    rw [u_prime_one_eq_uApprox hp]
    exact uApprox_antitone (x := 4 * q + 9) (y := 2 * L * j + 1)
      (by omega) hp.one_lt hpge'
  have hu1 : u (2 * L * j + 1) 1 ≤ 1 := u_le_one hp (by norm_num)
  have hzpseq : (1 : ℚ) / psiC L = 1 / ((L : ℚ) ^ 2 - L + 1) := by
    rw [psiC_prime_rat hL]
  have hzle : (1 : ℚ) / ((L : ℚ) ^ 2 - L + 1) ≤
      1 / ((q : ℚ) ^ 2 + 3 * q + 3) :=
    inv_sq_sub_add_one_le_of_ge_add_two hLge
  have hzm1 : (1 : ℚ) / ((q : ℚ) ^ 2 + 3 * q + 3) ≤ 1 :=
    inv_q_sq_add_three_q_add_three_le_one q
  set z : ℚ := (1 : ℚ) / ((L : ℚ) ^ 2 - L + 1)
  have hzpseq_inv : (psiC L : ℚ)⁻¹ = z := by
    calc
      (psiC L : ℚ)⁻¹ = 1 / (psiC L : ℚ) := by rw [one_div]
      _ = z := hzpseq
  set zm : ℚ := (1 : ℚ) / ((q : ℚ) ^ 2 + 3 * q + 3)
  set u0 : ℚ := u (2 * L * j + 1) 1
  set um : ℚ := uApprox (4 * q + 9)
  have hzle' : z ≤ zm := by
    dsimp [z, zm]
    exact hzle
  have hzm1' : zm ≤ 1 := by
    dsimp [zm]
    exact hzm1
  have hu' : u0 ≤ um := by
    dsimp [u0, um]
    exact hu
  have hu1' : u0 ≤ 1 := by
    dsimp [u0]
    exact hu1
  have hcorner := linear_combination_le_corner hu' hu1' hzle' hzm1'
  have hactual : sgConfigValue L (2 * L * j + 1) = (1 - u0) * z + u0 := by
    calc
      sgConfigValue L (2 * L * j + 1)
          = (1 - u (2 * L * j + 1) 1) * ((psiC L : ℚ))⁻¹ +
              u (2 * L * j + 1) 1 := by
            rw [sgConfigValue, div_eq_mul_inv]
      _ = (1 - u (2 * L * j + 1) 1) * z + u (2 * L * j + 1) 1 := by
            rw [hzpseq_inv]
      _ = (1 - u0) * z + u0 := by
            dsimp [u0]
  rw [hactual]
  refine hcorner.trans_eq ?_
  dsimp [zm, um]
  exact sg_weighted_jtwo_upper_eq_curve q

/-- At the strict interval endpoint `2q - 3`, the Sophie Germain pair curve
strictly exceeds the smallest possible index-two upper curve.  The shifted
polynomial certificate has only positive coefficients after `q = t + 2`. -/
theorem sgJTwoCurve_lt_sgPairCurve_two_sub_three {q : ℕ}
    (hq : q.Prime) (h5 : 5 ≤ q) :
    sgJTwoCurve (((q + 2 : ℕ) : ℚ)) <
      sgPairCurve ((2 * q - 3 : ℕ) : ℚ) := by
  set x : ℚ := (q : ℚ) with hxdef
  have hx5 : (5 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h5
  have hxpos : 0 < x := by linarith
  have hcasty : ((2 * q - 3 : ℕ) : ℚ) = 2 * x - 3 := by
    have hsucc : (2 * q - 3) + 3 = 2 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((2 * q - 3) + 3 : ℕ) : ℚ) = (2 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  have hcastz : (((q + 2 : ℕ) : ℚ)) = x + 2 := by
    rw [hxdef]
    norm_num
  rw [sgPairCurve, sgJTwoCurve, hcasty, hcastz]
  set y : ℚ := 2 * x - 3 with hydef
  set z : ℚ := x + 2 with hzdef
  have hypos : 0 < y := by rw [hydef]; linarith
  have hzpos : 0 < z := by rw [hzdef]; linarith
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by positivity
  have hJ1pos : 0 < z ^ 2 - z + 1 := by nlinarith [sq_nonneg (z - 1)]
  have hJ2pos : 0 < 16 * z ^ 2 + 4 * z + 1 := by positivity
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hJdenne : (z ^ 2 - z + 1) * (16 * z ^ 2 + 4 * z + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hJ1pos) (ne_of_gt hJ2pos)
  have hdenpos : 0 < ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) *
      ((z ^ 2 - z + 1) * (16 * z ^ 2 + 4 * z + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * z ^ 3 + 13 * z ^ 2 + 3 * z + 1) /
        ((z ^ 2 - z + 1) * (16 * z ^ 2 + 4 * z + 1)) =
      (128 * x ^ 6 + 3840 * x ^ 5 - 288 * x ^ 4 - 26824 * x ^ 3 +
        11176 * x ^ 2 + 53976 * x - 43024) /
        (((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) *
          ((z ^ 2 - z + 1) * (16 * z ^ 2 + 4 * z + 1))) := by
    rw [div_sub_div _ _ hSdenne hJdenne]
    congr 1
    rw [hydef, hzdef]
    ring
  have hnumpos : 0 < 128 * x ^ 6 + 3840 * x ^ 5 - 288 * x ^ 4 -
      26824 * x ^ 3 + 11176 * x ^ 2 + 53976 * x - 43024 := by
    set t : ℚ := x - 2 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 128 * x ^ 6 + 3840 * x ^ 5 - 288 * x ^ 4 -
        26824 * x ^ 3 + 11176 * x ^ 2 + 53976 * x - 43024 =
        128 * t ^ 6 + 5376 * t ^ 5 + 45792 * t ^ 4 + 144952 * t ^ 3 +
          181240 * t ^ 2 + 99352 * t + 21504 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * z ^ 3 + 13 * z ^ 2 + 3 * z + 1) /
        ((z ^ 2 - z + 1) * (16 * z ^ 2 + 4 * z + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith

/-- A Sophie Germain prime in the strict interval beats every family-B
configuration whose progression index is at least two. -/
theorem sg_pair_beats_j_ge_two {q ℓ L j : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hpℓ : (2 * ℓ + 1).Prime)
    (hqℓ : q < ℓ) (hℓle : ℓ ≤ 2 * q - 3)
    (hL : L.Prime) (hqL : q < L)
    (hj : 2 ≤ j) (hp : (2 * L * j + 1).Prime) :
    sgConfigValue L (2 * L * j + 1) < sgConfigValue ℓ (2 * ℓ + 1) := by
  have hqgt3 : 3 < q := by omega
  have hqne2 : q ≠ 2 := by omega
  have hqodd : Odd q := hq.odd_of_ne_two hqne2
  obtain ⟨a, ha⟩ := hqodd
  have h5 : 5 ≤ q := by omega
  have hupper := sgConfigValue_le_sgJTwoCurve_of_index_ge_two
    hq h5 hL hqL hj hp
  have hend := sgJTwoCurve_lt_sgPairCurve_two_sub_three hq h5
  have hmono : sgPairCurve ((2 * q - 3 : ℕ) : ℚ) ≤ sgPairCurve ℓ :=
    sgPairCurve_antitone (a := ℓ) (b := 2 * q - 3) hℓ.pos hℓle
  have hclosed : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
    sgConfigValue_two_mul_add_one_closed_form hℓ hpℓ
  rw [hclosed]
  exact lt_of_lt_of_le (lt_of_le_of_lt hupper hend) hmono


/-- A Sophie Germain prime strictly above `q`, with no interval upper bound. -/
def IsSGPrimeAbove (q ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ q < ℓ

/-- A Sophie Germain prime in the strict interval `(q, 2q - 3]`. -/
def IsStrictSGPrimeInInterval (q ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ q < ℓ ∧ ℓ ≤ 2 * q - 3

/-- Every nonempty set of strict-interval Sophie Germain primes has a least
witness. -/
lemma exists_least_strictSGPrimeInInterval {q : ℕ}
    (h : ∃ ℓ : ℕ, IsStrictSGPrimeInInterval q ℓ) :
    ∃ ℓ : ℕ, IsStrictSGPrimeInInterval q ℓ ∧
      ∀ ℓ' : ℕ, IsStrictSGPrimeInInterval q ℓ' → ℓ ≤ ℓ' := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun ℓ' hℓ' => Nat.find_min' h hℓ'⟩

/-- Every family-A configuration is bounded by the least family-A progression
prime. -/
lemma qConfigValue_le_familyAPrime {q p : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hp : p.Prime) (hdvd : q ∣ p - 1) :
    qConfigValue q p ≤ qConfigValue q (familyAPrime q) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hpA : (familyAPrime q).Prime := familyAPrime_prime hq0
  obtain ⟨j, hform⟩ :=
    exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hq hqodd hp hdvd
  have hjpos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hform
    have hp_eq1 : p = 1 := by simpa using hform
    have hpgt : 1 < p := hp.one_lt
    omega
  have hpj : (2 * q * j + 1).Prime := by
    rw [← hform]
    exact hp
  have hpAle : familyAPrime q ≤ p := by
    rw [hform]
    exact familyAPrime_le_of_prime_two_mul hq0 hjpos hpj
  exact qConfigValue_antitone_in_prime hq hpA hp hpAle

/-- When a strict-interval Sophie Germain prime exists, the configuration
maximum is exactly the larger of the least family-A value and the least
strict-interval Sophie Germain pair value.  Higher indices are dominated by
`sg_pair_beats_j_ge_two`, while all `j = 1` pairs are monotone in `ℓ`. -/
theorem configMax_eq_max_of_exists_strictSGPrimeInInterval {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hc : IsConfigMax q c)
    (hexists : ∃ ℓ : ℕ, IsStrictSGPrimeInInterval q ℓ) :
    ∃ ℓ : ℕ, IsStrictSGPrimeInInterval q ℓ ∧
      (∀ ℓ' : ℕ, IsStrictSGPrimeInInterval q ℓ' → ℓ ≤ ℓ') ∧
      c = max (qConfigValue q (familyAPrime q))
        (sgConfigValue ℓ (2 * ℓ + 1)) := by
  obtain ⟨ℓ, hs, hℓmin⟩ := exists_least_strictSGPrimeInInterval hexists
  have hs0 := hs
  obtain ⟨hℓ, hpℓ, hqℓ, hℓle⟩ := hs
  refine ⟨ℓ, hs0, hℓmin, ?_⟩
  have hq0 : q ≠ 0 := hq.ne_zero
  have hpA : (familyAPrime q).Prime := familyAPrime_prime hq0
  have hdvdA : q ∣ familyAPrime q - 1 := familyAPrime_dvd_pred hq0
  have hAconf : IsGeneralQConfigurationValue q
      (qConfigValue q (familyAPrime q)) :=
    Or.inl ⟨familyAPrime q, hpA, hdvdA, rfl⟩
  have hdvdℓ : ℓ ∣ 2 * ℓ + 1 - 1 := by
    use 2
    omega
  have hBconf : IsGeneralQConfigurationValue q (sgConfigValue ℓ (2 * ℓ + 1)) :=
    Or.inr ⟨ℓ, 2 * ℓ + 1, hℓ, hqℓ, hpℓ, hdvdℓ, rfl⟩
  have hAle : qConfigValue q (familyAPrime q) ≤ c := hc.2 _ hAconf
  have hBle : sgConfigValue ℓ (2 * ℓ + 1) ≤ c := hc.2 _ hBconf
  have hmaxle : max (qConfigValue q (familyAPrime q))
      (sgConfigValue ℓ (2 * ℓ + 1)) ≤ c := max_le hAle hBle
  have hc_le_max : c ≤ max (qConfigValue q (familyAPrime q))
      (sgConfigValue ℓ (2 * ℓ + 1)) := by
    rcases hc.1 with hvA | hvB
    · obtain ⟨p, hp, hdvd, rfl⟩ := hvA
      exact (qConfigValue_le_familyAPrime hq hqodd hp hdvd).trans (le_max_left _ _)
    · obtain ⟨L, p, hL, hqL, hp, hdvd, rfl⟩ := hvB
      by_cases hlarge : familyAPrime q ≤ p
      · have hlt : sgConfigValue L p < qConfigValue q (familyAPrime q) :=
          sgConfigValue_lt_qConfigValue_of_le hq hL hqL hpA hp hlarge
        exact hlt.le.trans (le_max_left _ _)
      · have hsmall : p < familyAPrime q := Nat.lt_of_not_ge hlarge
        have hLne2 : L ≠ 2 := by omega
        obtain ⟨j, hform⟩ :=
          exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hL hLne2 hp hdvd
        subst p
        have hjpos : 0 < j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          have hval1 : 2 * L * j + 1 = 1 := by simp [hj0]
          have hgt := hp.one_lt
          rw [hval1] at hgt
          omega
        by_cases hj2 : 2 ≤ j
        · have hlt := sg_pair_beats_j_ge_two hq hℓ hpℓ hqℓ hℓle hL hqL hj2 hp
          exact hlt.le.trans (le_max_right _ _)
        · have hj1 : j = 1 := by omega
          subst j
          have hpL1 : (2 * L + 1).Prime := by simpa using hp
          have hLstrict_or_large : IsStrictSGPrimeInInterval q L ∨ 2 * q - 3 < L := by
            by_cases hLle : L ≤ 2 * q - 3
            · exact Or.inl ⟨hL, hpL1, hqL, hLle⟩
            · exact Or.inr (Nat.lt_of_not_ge hLle)
          have hℓL : ℓ ≤ L := by
            rcases hLstrict_or_large with hLstrict | hLlarge
            · exact hℓmin L hLstrict
            · omega
          have hpℓ1 : (2 * ℓ * 1 + 1).Prime := by simpa using hpℓ
          have hpL1' : (2 * L * 1 + 1).Prime := by simpa using hpL1
          have hmono0 := sgConfigValue_two_mul_antitone_in_ell
            (j := 1) hℓ hL hℓL hpℓ1 hpL1'
          have hmono : sgConfigValue L (2 * L + 1) ≤ sgConfigValue ℓ (2 * ℓ + 1) := by
            simpa using hmono0
          have hform1 : 2 * L * 1 + 1 = 2 * L + 1 := by ring
          rw [hform1]
          exact hmono.trans (le_max_right _ _)
  exact le_antisymm hc_le_max hmaxle

/-- If `2q + 1` is prime, the family-A progression index is one. -/
lemma primeIndex_eq_one_of_two_mul_add_one_prime {q : ℕ}
    (hq0 : q ≠ 0) (hp : (2 * q + 1).Prime) : primeIndex q = 1 := by
  obtain ⟨hkpos, hkprime, hkmin⟩ := primeIndex_spec hq0
  have hpform : (2 * q * 1 + 1).Prime := by simpa using hp
  have hkle : primeIndex q ≤ 1 := hkmin 1 (by norm_num) hpform
  omega

/-- Under the strict prime condition, the maximum has the two-candidate form.
The first disjunct covers the case in which family A is the unique winner (in
particular when `2q + 1` is prime).  The second disjunct gives the least
Sophie Germain prime above `q` and the exact maximum of the two displayed
candidates.  When `4q + 1` is prime and `2q + 1` is composite, the index is
two, so no progression index beyond `j = 1` can compete. -/
theorem configMax_eq_two_candidates {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hstrict : SGConditionStrict q)
    (hc : IsConfigMax q c) :
    c = qConfigValue q (familyAPrime q) ∨
      ∃ ℓ : ℕ, IsSGPrimeAbove q ℓ ∧
        (∀ ℓ' : ℕ, IsSGPrimeAbove q ℓ' → ℓ ≤ ℓ') ∧
        c = max (qConfigValue q (familyAPrime q))
          (sgConfigValue ℓ (2 * ℓ + 1)) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  rcases hstrict with hfirst | hsecond | hinterval
  · have hk : primeIndex q = 1 := primeIndex_eq_one_of_two_mul_add_one_prime hq0 hfirst
    have hAeq := (configMax_eq_familyA_of_sophieGermain hq hqodd hk hc).1
    have hfam1 : familyAPrime q = 2 * q + 1 := by
      unfold familyAPrime
      rw [hk]
      ring
    rw [← hfam1] at hAeq
    exact Or.inl hAeq
  · by_cases hfirst' : (2 * q + 1).Prime
    · have hk : primeIndex q = 1 := primeIndex_eq_one_of_two_mul_add_one_prime hq0 hfirst'
      have hAeq := (configMax_eq_familyA_of_sophieGermain hq hqodd hk hc).1
      have hfam1 : familyAPrime q = 2 * q + 1 := by
        unfold familyAPrime
        rw [hk]
        ring
      rw [← hfam1] at hAeq
      exact Or.inl hAeq
    · have hk2 : primeIndex q = 2 :=
        primeIndex_eq_two_of_composite_one_of_prime_two hq0 hfirst' hsecond
      have hfam : familyAPrime q = 4 * q + 1 :=
        familyAPrime_eq_four_mul_add_one_of_index_two hq0 hk2
      have hcand := configMax_eq_candidates hq hqodd hc
      rcases hcand with hAeq | hBcase
      · exact Or.inl hAeq
      · obtain ⟨j, L, hjpos, hjk, hLwit, hLmin, hceq⟩ := hBcase
        rw [hk2] at hjk
        have hj1 : j = 1 := by omega
        subst j
        obtain ⟨hL, hqL, hpL, hsmall⟩ := hLwit
        have hpL1 : (2 * L + 1).Prime := by simpa using hpL
        have hceq1 : c = sgConfigValue L (2 * L + 1) := by simpa using hceq
        have hLleast : ∀ ℓ' : ℕ, IsSGPrimeAbove q ℓ' → L ≤ ℓ' := by
          intro ℓ' hℓ'
          obtain ⟨hℓp, hpℓp, hqℓp⟩ := hℓ'
          by_cases hsmallℓ : ℓ' < 2 * q
          · have hcompete : 2 * ℓ' * 1 + 1 < familyAPrime q := by
              rw [hfam]
              omega
            have hw : IsFamilyBCandidateWitness q 1 ℓ' :=
              ⟨hℓp, hqℓp, by simpa using hpℓp, hcompete⟩
            exact hLmin ℓ' hw
          · have hLlt : L < 2 * q := by
              have hs : 2 * L * 1 + 1 < familyAPrime q := hsmall
              rw [hfam] at hs
              omega
            omega
        have hpA : (familyAPrime q).Prime := familyAPrime_prime hq0
        have hdvdA : q ∣ familyAPrime q - 1 := familyAPrime_dvd_pred hq0
        have hAconf : IsGeneralQConfigurationValue q
            (qConfigValue q (familyAPrime q)) :=
          Or.inl ⟨familyAPrime q, hpA, hdvdA, rfl⟩
        have hAle : qConfigValue q (familyAPrime q) ≤ c := hc.2 _ hAconf
        rw [hceq1] at hAle
        have hmaxeq : max (qConfigValue q (familyAPrime q))
            (sgConfigValue L (2 * L + 1)) = sgConfigValue L (2 * L + 1) :=
          max_eq_right hAle
        refine Or.inr ⟨L, ⟨hL, hpL1, hqL⟩, hLleast, ?_⟩
        rw [hceq1, hmaxeq]
  · obtain ⟨ℓ, hs, hminstrict, hceq⟩ :=
      configMax_eq_max_of_exists_strictSGPrimeInInterval hq hqodd hc hinterval
    have hℓleast : ∀ ℓ' : ℕ, IsSGPrimeAbove q ℓ' → ℓ ≤ ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨hℓp, hpℓp, hqℓp⟩ := hℓ'
      by_cases hle : ℓ' ≤ 2 * q - 3
      · exact hminstrict ℓ' ⟨hℓp, hpℓp, hqℓp, hle⟩
      · obtain ⟨hℓprime, hpℓ, hqℓ, hℓle⟩ := hs
        omega
    exact Or.inr ⟨ℓ, ⟨hs.1, hs.2.1, hs.2.2.1⟩, hℓleast, hceq⟩

end PsiQ2
