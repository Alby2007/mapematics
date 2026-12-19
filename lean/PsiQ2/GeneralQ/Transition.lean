import PsiQ2.GeneralQ.Candidates
import PsiQ2.GeneralQ.SGCondition
import PsiQ2.GeneralQ.SmallCases
import PsiQ2.GeneralQ.Consistency
import Mathlib.Tactic.NormNum.Prime

/-!
# The index-two extremal-family transition

For index two there is only one competing shape-B progression.  Two explicit
shifted-polynomial certificates compare it with the family-A value at the
integer endpoints `2q - 7` and `2q - 5`, yielding the exact transition rule.
-/

namespace PsiQ2

/-- At the algebraic endpoint `ℓ = 2q - 7`, the faithful `p = 2ℓ+1`
curve strictly exceeds the index-two family-A value.  The proof is the
`c = 7` shifted-polynomial certificate. -/
theorem sgPairCurve_two_sub_seven_gt_qConfig_four {q : ℕ}
    (hq : q.Prime) (h5 : 5 ≤ q) (hp : (4 * q + 1).Prime) :
    qConfigValue q (4 * q + 1) < sgPairCurve ((2 * q - 7 : ℕ) : ℚ) := by
  rw [qConfigValue_four_mul_add_one_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx5 : (5 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h5
  have hxpos : 0 < x := by linarith
  have hcast : ((2 * q - 7 : ℕ) : ℚ) = 2 * x - 7 := by
    have hsucc : (2 * q - 7) + 7 = 2 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((2 * q - 7) + 7 : ℕ) : ℚ) = (2 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 2 * x - 7 with hydef
  have hypos : 0 < y := by rw [hydef]; linarith
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by positivity
  have hA1pos : 0 < 16 * x ^ 2 + 4 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (16 * x ^ 2 + 4 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
      ((16 * x ^ 2 + 4 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff : (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * x ^ 5 + 13 * x ^ 4 - 13 * x ^ 3 + 13 * x ^ 2 + 3 * x + 1) /
        ((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (128 * x ^ 8 + 3328 * x ^ 7 - 46624 * x ^ 6 + 200184 * x ^ 5 -
        363464 * x ^ 4 + 286472 * x ^ 3 - 111272 * x ^ 2 - 20776 * x - 10976) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) *
          ((16 * x ^ 2 + 4 * x + 1) *
            (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
    rw [div_sub_div _ _ hSdenne hAdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 128 * x ^ 8 + 3328 * x ^ 7 - 46624 * x ^ 6 +
      200184 * x ^ 5 - 363464 * x ^ 4 + 286472 * x ^ 3 -
      111272 * x ^ 2 - 20776 * x - 10976 := by
    set t : ℚ := x - 5 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 128 * x ^ 8 + 3328 * x ^ 7 - 46624 * x ^ 6 +
        200184 * x ^ 5 - 363464 * x ^ 4 + 286472 * x ^ 3 -
        111272 * x ^ 2 - 20776 * x - 10976 =
        128 * t ^ 8 + 8448 * t ^ 7 + 159456 * t ^ 6 + 1444664 * t ^ 5 +
          7317136 * t ^ 4 + 21703192 * t ^ 3 + 37196208 * t ^ 2 +
          33994904 * t + 12822344 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * x ^ 5 + 13 * x ^ 4 - 13 * x ^ 3 + 13 * x ^ 2 + 3 * x + 1) /
        ((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- At the algebraic endpoint `ℓ = 2q - 5`, the faithful `p = 2ℓ+1`
curve is strictly below the index-two family-A value for `q ≥ 29`.  This is
the `c = 5` shifted-polynomial certificate. -/
theorem sgPairCurve_two_sub_five_lt_qConfig_four {q : ℕ}
    (hq : q.Prime) (h29 : 29 ≤ q) (hp : (4 * q + 1).Prime) :
    sgPairCurve ((2 * q - 5 : ℕ) : ℚ) < qConfigValue q (4 * q + 1) := by
  rw [qConfigValue_four_mul_add_one_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  have hx29 : (29 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast h29
  have hxpos : 0 < x := by linarith
  have hcast : ((2 * q - 5 : ℕ) : ℚ) = 2 * x - 5 := by
    have hsucc : (2 * q - 5) + 5 = 2 * q := Nat.sub_add_cancel (by omega)
    have hcastsum : (((2 * q - 5) + 5 : ℕ) : ℚ) = (2 * q : ℕ) := by
      exact_mod_cast hsucc
    rw [hxdef]
    norm_num at hcastsum ⊢
    linarith
  rw [sgPairCurve, hcast]
  set y : ℚ := 2 * x - 5 with hydef
  have hypos : 0 < y := by rw [hydef]; linarith
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by positivity
  have hA1pos : 0 < 16 * x ^ 2 + 4 * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (16 * x ^ 2 + 4 * x + 1) *
      (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  have hdenpos : 0 < ((16 * x ^ 2 + 4 * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) *
      ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) := by positivity
  have hdiff : (4 * x ^ 5 + 13 * x ^ 4 - 13 * x ^ 3 + 13 * x ^ 2 + 3 * x + 1) /
        ((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) -
      (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) =
      (128 * x ^ 8 - 4608 * x ^ 7 + 32224 * x ^ 6 - 93528 * x ^ 5 +
        131168 * x ^ 4 - 91552 * x ^ 3 + 27840 * x ^ 2 + 4400 * x + 3000) /
        (((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) *
          ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1))) := by
    rw [div_sub_div _ _ hAdenne hSdenne]
    congr 1
    rw [hydef]
    ring
  have hnumpos : 0 < 128 * x ^ 8 - 4608 * x ^ 7 + 32224 * x ^ 6 -
      93528 * x ^ 5 + 131168 * x ^ 4 - 91552 * x ^ 3 +
      27840 * x ^ 2 + 4400 * x + 3000 := by
    set t : ℚ := x - 29 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 128 * x ^ 8 - 4608 * x ^ 7 + 32224 * x ^ 6 -
        93528 * x ^ 5 + 131168 * x ^ 4 - 91552 * x ^ 3 +
        27840 * x ^ 2 + 4400 * x + 3000 =
        128 * t ^ 8 + 25088 * t ^ 7 + 2110944 * t ^ 6 +
          98951912 * t ^ 5 + 2796855208 * t ^ 4 + 47900412528 * t ^ 3 +
          466738652816 * t ^ 2 + 2124773862488 * t + 1883894095888 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (4 * x ^ 5 + 13 * x ^ 4 - 13 * x ^ 3 + 13 * x ^ 2 + 3 * x + 1) /
        ((16 * x ^ 2 + 4 * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) -
      (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  linarith


/-- In index two, the family-A prime is exactly `4q + 1`. -/
lemma familyAPrime_eq_four_mul_add_one_of_index_two {q : ℕ}
    (_hq : q ≠ 0) (h2 : primeIndex q = 2) :
    familyAPrime q = 4 * q + 1 := by
  unfold familyAPrime
  rw [h2]
  ring

/-- A Sophie Germain prime at or before `2q - 7` gives a shape-B value
strictly above the index-two family-A value. -/
lemma sgConfigValue_gt_qConfig_four_of_le_two_sub_seven {q ℓ : ℕ}
    (hq : q.Prime) (h29 : 29 ≤ q) (hp4 : (4 * q + 1).Prime)
    (hℓ : ℓ.Prime) (hqℓ : q < ℓ) (hpℓ : (2 * ℓ + 1).Prime)
    (hle : ℓ ≤ 2 * q - 7) :
    qConfigValue q (4 * q + 1) < sgConfigValue ℓ (2 * ℓ + 1) := by
  have hcurve : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
    sgConfigValue_two_mul_add_one_closed_form hℓ hpℓ
  have hmono : sgPairCurve (2 * q - 7 : ℕ) ≤ sgPairCurve ℓ :=
    sgPairCurve_antitone (a := ℓ) (b := 2 * q - 7) (by omega) hle
  have hend : qConfigValue q (4 * q + 1) < sgPairCurve (2 * q - 7 : ℕ) :=
    sgPairCurve_two_sub_seven_gt_qConfig_four hq (by omega) hp4
  rw [hcurve]
  exact lt_of_lt_of_le hend hmono

/-- When a Sophie Germain prime is beyond `2q - 7`, parity forces it to be at
least `2q - 5`, where its shape-B value is strictly below the index-two
family-A value. -/
lemma sgConfigValue_lt_qConfig_four_of_not_le_two_sub_seven {q ℓ : ℕ}
    (hq : q.Prime) (h29 : 29 ≤ q) (hp4 : (4 * q + 1).Prime)
    (hℓ : ℓ.Prime) (hqℓ : q < ℓ) (hpℓ : (2 * ℓ + 1).Prime)
    (hnot : ¬ ℓ ≤ 2 * q - 7) :
    sgConfigValue ℓ (2 * ℓ + 1) < qConfigValue q (4 * q + 1) := by
  have hqodd : q ≠ 2 := by omega
  have hℓne2 : ℓ ≠ 2 := by omega
  obtain ⟨a, ha⟩ := hq.odd_of_ne_two hqodd
  obtain ⟨b, hb⟩ := hℓ.odd_of_ne_two hℓne2
  have hge : 2 * q - 5 ≤ ℓ := by omega
  have hcurve : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
    sgConfigValue_two_mul_add_one_closed_form hℓ hpℓ
  have hmono : sgPairCurve ℓ ≤ sgPairCurve (2 * q - 5 : ℕ) :=
    sgPairCurve_antitone (a := 2 * q - 5) (b := ℓ) (by omega) hge
  have hend : sgPairCurve (2 * q - 5 : ℕ) < qConfigValue q (4 * q + 1) :=
    sgPairCurve_two_sub_five_lt_qConfig_four hq h29 hp4
  rw [hcurve]
  exact lt_of_le_of_lt hmono hend


/-- Exact index-two transition rule.  For `q ≥ 29`, family B wins precisely
when a Sophie Germain prime occurs at or before `2q - 7`. -/
theorem familyB_wins_iff_of_index_two {q : ℕ} {c : ℚ}
    (hq : q.Prime) (h29 : 29 ≤ q) (h2 : primeIndex q = 2)
    (hc : IsConfigMax q c) :
    (∃ ℓ : ℕ, ℓ.Prime ∧ q < ℓ ∧ (2 * ℓ + 1).Prime ∧
        c = sgConfigValue ℓ (2 * ℓ + 1)) ↔
      ∃ ℓ : ℕ, ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ q < ℓ ∧ ℓ ≤ 2 * q - 7 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqodd : q ≠ 2 := by omega
  have hp4 : (4 * q + 1).Prime := by
    have h := primeIndex_prime hq0
    rw [h2] at h
    have hexpr : 2 * q * 2 + 1 = 4 * q + 1 := by ring
    rwa [hexpr] at h
  have hfam : familyAPrime q = 4 * q + 1 :=
    familyAPrime_eq_four_mul_add_one_of_index_two hq0 h2
  have hpA : (familyAPrime q).Prime := by
    rw [hfam]
    exact hp4
  have hdvdA : q ∣ familyAPrime q - 1 := familyAPrime_dvd_pred hq0
  have hAconf : IsGeneralQConfigurationValue q
      (qConfigValue q (familyAPrime q)) :=
    Or.inl ⟨familyAPrime q, hpA, hdvdA, rfl⟩
  constructor
  · intro hwin
    obtain ⟨ℓ, hℓ, hqℓ, hpℓ, hceq⟩ := hwin
    by_cases hle : ℓ ≤ 2 * q - 7
    · exact ⟨ℓ, hℓ, hpℓ, hqℓ, hle⟩
    · exfalso
      have hlt : sgConfigValue ℓ (2 * ℓ + 1) < qConfigValue q (familyAPrime q) := by
        rw [hfam]
        exact sgConfigValue_lt_qConfig_four_of_not_le_two_sub_seven
          hq h29 hp4 hℓ hqℓ hpℓ hle
      have hAle : qConfigValue q (familyAPrime q) ≤ c := hc.2 _ hAconf
      rw [hceq] at hAle
      exact (not_lt_of_ge hAle) hlt
  · intro hex
    obtain ⟨ℓ, hℓ, hpℓ, hqℓ, hle⟩ := hex
    have hdvdℓ : ℓ ∣ 2 * ℓ + 1 - 1 := by
      use 2
      omega
    have hBconf : IsGeneralQConfigurationValue q (sgConfigValue ℓ (2 * ℓ + 1)) :=
      Or.inr ⟨ℓ, 2 * ℓ + 1, hℓ, hqℓ, hpℓ, hdvdℓ, rfl⟩
    have hB_le_c : sgConfigValue ℓ (2 * ℓ + 1) ≤ c := hc.2 _ hBconf
    have hgt : qConfigValue q (familyAPrime q) < sgConfigValue ℓ (2 * ℓ + 1) := by
      rw [hfam]
      exact sgConfigValue_gt_qConfig_four_of_le_two_sub_seven
        hq h29 hp4 hℓ hqℓ hpℓ hle
    have hcand := configMax_eq_candidates hq hqodd hc
    rcases hcand with hAeq | hBcase
    · have hB_le_A : sgConfigValue ℓ (2 * ℓ + 1) ≤ qConfigValue q (familyAPrime q) := by
        rw [← hAeq]
        exact hB_le_c
      exact False.elim ((not_lt_of_ge hB_le_A) hgt)
    · obtain ⟨j, L, hjpos, hjk, hLwit, hLmin, hceq⟩ := hBcase
      rw [h2] at hjk
      have hj1 : j = 1 := by omega
      subst j
      obtain ⟨hLprime, hqL, hpL, hsmall⟩ := hLwit
      have hpL' : (2 * L + 1).Prime := by
        simpa using hpL
      have hceq' : c = sgConfigValue L (2 * L + 1) := by
        simpa using hceq
      exact ⟨L, hLprime, hqL, hpL', hceq'⟩


/-- In index two there are no exact ties between the best family-A value and
any family-B configuration value. -/
theorem no_tie_of_index_two {q ℓ p : ℕ}
    (hq : q.Prime) (h29 : 29 ≤ q) (h2 : primeIndex q = 2)
    (hℓ : ℓ.Prime) (hqℓ : q < ℓ) (hp : p.Prime) (hdvd : ℓ ∣ p - 1) :
    sgConfigValue ℓ p ≠ qConfigValue q (familyAPrime q) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hp4 : (4 * q + 1).Prime := by
    have h := primeIndex_prime hq0
    rw [h2] at h
    have hexpr : 2 * q * 2 + 1 = 4 * q + 1 := by ring
    rwa [hexpr] at h
  have hfam : familyAPrime q = 4 * q + 1 :=
    familyAPrime_eq_four_mul_add_one_of_index_two hq0 h2
  have hpA : (familyAPrime q).Prime := by
    rw [hfam]
    exact hp4
  intro heq
  by_cases hlarge : familyAPrime q ≤ p
  · have hlt : sgConfigValue ℓ p < qConfigValue q (familyAPrime q) :=
      sgConfigValue_lt_qConfigValue_of_le hq hℓ hqℓ hpA hp hlarge
    linarith
  · have hsmall : p < familyAPrime q := Nat.lt_of_not_ge hlarge
    have hℓne2 : ℓ ≠ 2 := by omega
    obtain ⟨j, hform⟩ :=
      exists_eq_two_mul_mul_add_one_of_odd_prime_dvd_pred hℓ hℓne2 hp hdvd
    subst p
    have hjpos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have hval1 : 2 * ℓ * j + 1 = 1 := by
        simp [hj0]
      have hgt := hp.one_lt
      rw [hval1] at hgt
      omega
    have hkpos : 0 < primeIndex q := primeIndex_pos hq0
    have hjk : j < primeIndex q :=
      index_lt_of_familyBCandidate hq hkpos hqℓ hjpos hsmall
    rw [h2] at hjk
    have hj1 : j = 1 := by omega
    subst j
    have hpℓ : (2 * ℓ + 1).Prime := by
      simpa using hp
    have heq' : sgConfigValue ℓ (2 * ℓ + 1) =
        qConfigValue q (familyAPrime q) := by
      simpa using heq
    by_cases hle : ℓ ≤ 2 * q - 7
    · have hgt : qConfigValue q (familyAPrime q) <
          sgConfigValue ℓ (2 * ℓ + 1) := by
        rw [hfam]
        exact sgConfigValue_gt_qConfig_four_of_le_two_sub_seven
          hq h29 hp4 hℓ hqℓ hpℓ hle
      linarith
    · have hlt : sgConfigValue ℓ (2 * ℓ + 1) <
          qConfigValue q (familyAPrime q) := by
        rw [hfam]
        exact sgConfigValue_lt_qConfig_four_of_not_le_two_sub_seven
          hq h29 hp4 hℓ hqℓ hpℓ hle
      linarith


/-- A prime has index two exactly when the first progression member is
composite and the second is prime. -/
lemma primeIndex_eq_two_of_composite_one_of_prime_two {q : ℕ}
    (hq0 : q ≠ 0) (h1not : ¬ (2 * q + 1).Prime) (h2prime : (4 * q + 1).Prime) :
    primeIndex q = 2 := by
  obtain ⟨hkpos, hkprime, hkmin⟩ := primeIndex_spec hq0
  have hexpr : 2 * q * 2 + 1 = 4 * q + 1 := by ring
  have hp2form : (2 * q * 2 + 1).Prime := by
    rw [hexpr]
    exact h2prime
  have hkle : primeIndex q ≤ 2 := hkmin 2 (by norm_num) hp2form
  by_cases hk1 : primeIndex q = 1
  · have hp1form : (2 * q * 1 + 1).Prime := by
      rw [hk1] at hkprime
      exact hkprime
    have hp1 : (2 * q + 1).Prime := by
      simpa using hp1form
    exact False.elim (h1not hp1)
  · omega

theorem primeIndex_seven : primeIndex 7 = 2 :=
  primeIndex_eq_two_of_composite_one_of_prime_two (by norm_num) (by norm_num) (by norm_num)

theorem primeIndex_thirteen : primeIndex 13 = 2 :=
  primeIndex_eq_two_of_composite_one_of_prime_two (by norm_num) (by norm_num) (by norm_num)

theorem no_index_two_transition_witness_seven :
    ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ 7 < ℓ ∧ ℓ ≤ 2 * 7 - 7 := by
  rintro ⟨ℓ, hℓ, hp2, hgt, hle⟩
  norm_num at hle
  omega

theorem no_index_two_transition_witness_thirteen :
    ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ 13 < ℓ ∧ ℓ ≤ 2 * 13 - 7 := by
  rintro ⟨ℓ, hℓ, hp2, hgt, hle⟩
  norm_num at hle
  interval_cases ℓ
  all_goals norm_num at hℓ
  all_goals norm_num at hp2

/-- The small index-two case `q = 7` is on the family-A side. -/
theorem q7_index_two_familyA {c : ℚ} (hc : IsConfigMax 7 c) :
    primeIndex 7 = 2 ∧
      ¬ (∃ ℓ : ℕ, ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ 7 < ℓ ∧ ℓ ≤ 2 * 7 - 7) ∧
      c = qConfigValue 7 29 :=
  ⟨primeIndex_seven, no_index_two_transition_witness_seven, configMax_eq_q7 hc⟩

/-- The small index-two case `q = 13` is on the family-A side. -/
theorem q13_index_two_familyA {c : ℚ} (hc : IsConfigMax 13 c) :
    primeIndex 13 = 2 ∧
      ¬ (∃ ℓ : ℕ, ℓ.Prime ∧ (2 * ℓ + 1).Prime ∧ 13 < ℓ ∧ ℓ ≤ 2 * 13 - 7) ∧
      c = qConfigValue 13 53 :=
  ⟨primeIndex_thirteen, no_index_two_transition_witness_thirteen, configMax_eq_q13 hc⟩

end PsiQ2
