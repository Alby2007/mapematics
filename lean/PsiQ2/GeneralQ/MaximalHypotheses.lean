import PsiQ2.GeneralQ.ConfigMax
import PsiQ2.General.CyclicPrimeDrop

/-!
# v3 hypotheses from a maximal configuration

A maximal configuration value automatically dominates the Step 4b expression
for every certified drop.  Together with the Step 1 threshold inequality, this
discharges all numerical hypotheses of the v3 parametric framework.
-/

namespace PsiQ2

lemma u_le_qConfigValue {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    u p 1 ≤ qConfigValue q p := by
  rw [qConfigValue]
  have hu1 : u p 1 ≤ 1 := u_le_one hp (by norm_num)
  have hz0 : 0 < (psiC q : ℚ) / psiC (q ^ 2) := by
    apply div_pos
    · exact_mod_cast psiC_pos hq.ne_zero
    · exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  nlinarith

lemma u_le_sgConfigValue {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) :
    u p 1 ≤ sgConfigValue ℓ p := by
  rw [sgConfigValue]
  have hu1 : u p 1 ≤ 1 := u_le_one hp (by norm_num)
  have hz0 : 0 < (1 : ℚ) / psiC ℓ := by
    apply div_pos
    · norm_num
    · exact_mod_cast psiC_pos hℓ.ne_zero
  rw [div_eq_mul_inv]
  have hzi0 : 0 < (psiC ℓ : ℚ)⁻¹ := inv_pos.mpr (by
    exact_mod_cast psiC_pos hℓ.ne_zero)
  nlinarith

/-- Maximality of the configuration value implies the v3 case-(iii)
numerical hypothesis. -/
theorem configMax_case3 {q : ℕ} (hq : q.Prime) {c : ℚ} (hc : IsConfigMax q c)
    (r : ℕ) (hrprime : r.Prime) (hqr : q < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) :
    hlmF (r : ℚ) < c := by
  obtain ⟨ℓ, hℓprime, hqℓ, hℓpred⟩ := hexp
  have hult : hlmF (r : ℚ) < u r 1 := hlmF_lt_u_prime_one hrprime
  rcases eq_or_lt_of_le hqℓ with hℓq | hlt
  · subst ℓ
    have hconfval : IsGeneralQConfigurationValue q (qConfigValue q r) :=
      Or.inl ⟨r, hrprime, hℓpred, rfl⟩
    have hle : qConfigValue q r ≤ c := hc.2 _ hconfval
    have huconf : u r 1 ≤ qConfigValue q r := u_le_qConfigValue hq hrprime
    exact (hult.trans_le huconf).trans_le hle
  · have hconfval : IsGeneralQConfigurationValue q (sgConfigValue ℓ r) :=
      Or.inr ⟨ℓ, r, hℓprime, hlt, hrprime, hℓpred, rfl⟩
    have hle : sgConfigValue ℓ r ≤ c := hc.2 _ hconfval
    have huconf : u r 1 ≤ sgConfigValue ℓ r := u_le_sgConfigValue hℓprime hrprime
    exact (hult.trans_le huconf).trans_le hle


/-- Maximality implies the Step 4b numerical comparison, uniformly in the
certified drop prime. -/
theorem configMax_step4b {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) {c : ℚ}
    (hc : IsConfigMax q c)
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = q) (hq2s : q ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : q ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c := by
  have hu : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  rcases eq_or_lt_of_le hqℓ with hℓq | hlt
  · subst ℓ
    have hz : (psiC d : ℚ) / psiC s ≤ (psiC q : ℚ) / psiC (q ^ 2) :=
      sg_z_bound hq hqodd hsodd hsmin hq2s hds hdne
    have hzle1 : (psiC q : ℚ) / psiC (q ^ 2) ≤ 1 :=
      (sg_zmax_lt_one hq).le
    have hlecorner : (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤
        qConfigValue q r := by
      rw [qConfigValue]
      exact linear_combination_le_corner hu hu1 hz hzle1
    have hconfval : IsGeneralQConfigurationValue q (qConfigValue q r) :=
      Or.inl ⟨r, hrprime, hℓpred, rfl⟩
    exact hlecorner.trans (hc.2 _ hconfval)
  · have hs0 : s ≠ 0 := by
      rcases hsodd with ⟨k, hk⟩
      omega
    have hzquad : (psiC d : ℚ) / psiC s ≤ 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) :=
      psiC_div_le_inv_quad_of_prime_dvd_div hs0 hds hℓprime hℓquot
    have hpsieq : (psiC ℓ : ℚ) = (ℓ : ℚ) ^ 2 - ℓ + 1 :=
      psiC_prime_rat hℓprime
    have hz : (psiC d : ℚ) / psiC s ≤ (psiC ℓ : ℚ)⁻¹ := by
      rw [hpsieq]
      simpa [one_div] using hzquad
    have hpsi1 : (1 : ℚ) ≤ psiC ℓ := by
      rw [hpsieq]
      have hℓ2 : (2 : ℚ) ≤ ℓ := by exact_mod_cast hℓprime.two_le
      nlinarith [sq_nonneg ((ℓ : ℚ) - 1)]
    have hzle1 : (psiC ℓ : ℚ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hpsi1
    have hlecorner : (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤
        sgConfigValue ℓ r := by
      rw [sgConfigValue, div_eq_mul_inv]
      exact linear_combination_le_corner hu hu1 hz hzle1
    have hconfval : IsGeneralQConfigurationValue q (sgConfigValue ℓ r) :=
      Or.inr ⟨ℓ, r, hℓprime, hlt, hrprime, hℓpred, rfl⟩
    exact hlecorner.trans (hc.2 _ hconfval)


/-- The v3 non-normal numerical inequality follows from the Step 1 threshold
when `11 ≤ q`. -/
theorem nonnormal_of_step1 {q : ℕ} {c : ℚ} (h11 : 11 ≤ q)
    (hstep : (q : ℚ) + 3 < 4 * q * (q + 2) * c) :
    1 / ((q : ℚ) ^ 2 + 3 * q + 3) +
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 < c := by
  set x : ℚ := (q : ℚ)
  have hx11 : (11 : ℚ) ≤ x := by
    dsimp [x]
    exact_mod_cast h11
  have hxpos : 0 < x := by linarith
  have ht0 : 0 ≤ x - 11 := by linarith
  have hPpos : 0 < x ^ 6 - 2 * x ^ 5 - 24 * x ^ 4 - 71 * x ^ 3 -
      116 * x ^ 2 - 84 * x - 24 := by
    have hshift : x ^ 6 - 2 * x ^ 5 - 24 * x ^ 4 - 71 * x ^ 3 -
        116 * x ^ 2 - 84 * x - 24 =
        (x - 11) ^ 6 + 64 * (x - 11) ^ 5 + 1681 * (x - 11) ^ 4 +
          23073 * (x - 11) ^ 3 + 173112 * (x - 11) ^ 2 +
          663711 * (x - 11) + 988590 := by ring
    rw [hshift]
    have h2 := pow_nonneg ht0 2
    have h3 := pow_nonneg ht0 3
    have h4 := pow_nonneg ht0 4
    have h5 := pow_nonneg ht0 5
    have h6 := pow_nonneg ht0 6
    nlinarith
  have hdenpos : 0 < 4 * x ^ 4 * (x + 2) * (x ^ 2 + 3 * x + 3) := by positivity
  have hdiff : (x + 3) / (4 * x * (x + 2)) -
      (1 / (x ^ 2 + 3 * x + 3) + (x + 1) ^ 2 / x ^ 4) =
      (x ^ 6 - 2 * x ^ 5 - 24 * x ^ 4 - 71 * x ^ 3 -
        116 * x ^ 2 - 84 * x - 24) /
        (4 * x ^ 4 * (x + 2) * (x ^ 2 + 3 * x + 3)) := by
    field_simp
    ring
  have hdiffpos : 0 < (x + 3) / (4 * x * (x + 2)) -
      (1 / (x ^ 2 + 3 * x + 3) + (x + 1) ^ 2 / x ^ 4) := by
    rw [hdiff]
    exact div_pos hPpos hdenpos
  have hstepdiv : (x + 3) / (4 * x * (x + 2)) < c := by
    have hd : 0 < 4 * x * (x + 2) := by positivity
    rw [div_lt_iff₀ hd]
    have hstepx : x + 3 < 4 * x * (x + 2) * c := by
      dsimp [x]
      exact hstep
    nlinarith
  linarith

/-- Maximality of the configuration value, together with the Step 1 threshold
inequality, discharges all numerical hypotheses of the v3 framework. -/
theorem configMax_hypotheses {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q)
    {c : ℚ} (hc : IsConfigMax q c)
    (hstep : (q : ℚ) + 3 < 4 * q * (q + 2) * c) :
    Q2HypothesesV3 q c where
  q_prime := hq
  q_ge_five := by omega
  c_pos := configMax_pos hq hc
  step1 := by
    intro r hrprime hqr
    have hqpos : 0 < (q : ℚ) := by exact_mod_cast hq.pos
    have hrpos : 0 < (r : ℚ) := by exact_mod_cast hrprime.pos
    have hcpos : 0 < c := configMax_pos hq hc
    have hrge : q + 2 ≤ r :=
      odd_prime_ge_add_two_of_lt hq (by omega) hrprime hqr
    have hq2pos : 0 < ((q : ℚ) + 2) := by positivity
    have hbase : ((q : ℚ) + 3) / (q + 2) < 4 * q * c := by
      rw [div_lt_iff₀ hq2pos]
      nlinarith [hstep]
    have hratio : ((r : ℚ) + 1) / r ≤ ((q : ℚ) + 3) / (q + 2) := by
      rw [div_le_div_iff₀ hrpos hq2pos]
      have hrgeQ : ((q : ℚ) + 2) ≤ r := by exact_mod_cast hrge
      nlinarith
    have hstrict : ((r : ℚ) + 1) / r < 4 * q * c :=
      lt_of_le_of_lt hratio hbase
    have hfactor : 0 < 4 * (q : ℚ) * c := by positivity
    rw [div_lt_iff₀ hrpos] at hstrict
    nlinarith
  nonnormal := nonnormal_of_step1 h11 hstep
  case3 := fun r hrprime hqr hexp => (configMax_case3 hq hc r hrprime hqr hexp).le
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      configMax_step4b hq (by omega) hc r a s d ℓ hrprime hqr ha hsodd hsmin
        hq2s hds hdne hℓprime hqℓ hℓquot hℓpred

end PsiQ2
