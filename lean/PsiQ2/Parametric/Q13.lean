import PsiQ2.Parametric.ClassificationV3
import PsiQ2.Parametric.SophieGermain
import PsiQ2.General.CyclicPrimeDrop
import Mathlib.Tactic.NormNum.Prime

/-!
# The sharp `q = 13` numerical bundle

This module instantiates the v3 parametric framework at `q = 13` and
`p = 53`.  The exceptional Step 4b primes `17`, `19`, and `23` are treated
separately; larger primes use the uniform `ell = 29` corner.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

theorem qConfigValue_thirteen : qConfigValue 13 53 = 610047 / 24372799 := by
  have hp53 : Nat.Prime 53 := by norm_num
  have hq13 : Nat.Prime 13 := by norm_num
  rw [qConfigValue, u_prime_one_eq hp53, sg_z_ratio_eq hq13]
  norm_num

theorem q13_nonnormal :
    1 / ((13 : ℚ) ^ 2 + 3 * 13 + 3) + ((13 : ℚ) + 1) ^ 2 / (13 : ℚ) ^ 4 <
      qConfigValue 13 53 := by
  rw [qConfigValue_thirteen]
  norm_num

theorem q13_step1 (r : ℕ) (hrprime : r.Prime) (hqr : 13 < r) :
    ((r : ℚ) + 1) < 4 * 13 * (r : ℚ) * qConfigValue 13 53 := by
  rw [qConfigValue_thirteen]
  have hrge17 : 17 ≤ r := by
    by_contra hltge
    have hlt : r < 17 := by omega
    have hrne2 : r ≠ 2 := by omega
    have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
    obtain ⟨k, hk⟩ := hrodd
    have hr15 : r = 15 := by omega
    have h3dvd : 3 ∣ r := by
      rw [hr15]
      norm_num
    have h3eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrprime).mp h3dvd
    omega
  have hrQ : (17 : ℚ) ≤ r := by exact_mod_cast hrge17
  nlinarith

lemma q13_pred_lower_47 {r ℓ : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (hℓprime : ℓ.Prime) (hℓge : 13 ≤ ℓ) (hℓpred : ℓ ∣ r - 1) : 47 ≤ r := by
  by_contra hnot
  have hrlt : r < 47 := by omega
  have hℓle0 : ℓ ≤ r - 1 := Nat.le_of_dvd (by omega) hℓpred
  interval_cases r
  all_goals norm_num at hrprime
  all_goals interval_cases ℓ
  all_goals norm_num at *


lemma even_factor_pred_of_odd_prime {r ℓ : ℕ}
    (hrprime : r.Prime) (hrgt2 : 2 < r) (hℓprime : ℓ.Prime) (hℓge3 : 3 ≤ ℓ)
    (hdiv : ℓ ∣ r - 1) :
    ∃ k : ℕ, 0 < k ∧ Even k ∧ r - 1 = ℓ * k := by
  have hℓne2 : ℓ ≠ 2 := by omega
  have hℓodd : Odd ℓ := hℓprime.odd_of_ne_two hℓne2
  have hrne2 : r ≠ 2 := by omega
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  obtain ⟨t, ht⟩ := hrodd
  have hreven : Even (r - 1) := by
    use t
    omega
  obtain ⟨k, hk⟩ := hdiv
  have hkeven : Even k := by
    by_contra hknoteven
    have hkodd : Odd k := Nat.not_even_iff_odd.mp hknoteven
    have hprododd : Odd (ℓ * k) := Nat.odd_mul.mpr ⟨hℓodd, hkodd⟩
    have hm1odd : Odd (r - 1) := by
      rw [hk]
      exact hprododd
    exact (Nat.not_even_iff_odd.mpr hm1odd) hreven
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    have hrle1 : r ≤ 1 := by omega
    have hrg1 : 1 < r := hrprime.one_lt
    omega
  exact ⟨k, hkpos, hkeven, hk⟩

lemma q13_pred_lower_53_of_ell_eq {r : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (h13pred : 13 ∣ r - 1) : 53 ≤ r := by
  obtain ⟨k, hkpos, hkeven, hk⟩ := even_factor_pred_of_odd_prime hrprime (by omega) (by norm_num) (by norm_num) h13pred
  by_contra hnot
  have hrlt : r < 53 := by omega
  obtain ⟨m, hm⟩ := hkeven
  have hk2 : k = 2 := by omega
  rw [hk2] at hk
  have hr27 : r = 27 := by omega
  rw [hr27] at hrprime
  norm_num at hrprime

lemma q13_pred_lower_103_of_ell_eq17 {r : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (h17pred : 17 ∣ r - 1) : 103 ≤ r := by
  obtain ⟨k, hkpos, hkeven, hk⟩ := even_factor_pred_of_odd_prime hrprime (by omega) (by norm_num) (by norm_num) h17pred
  by_contra hnot
  have hrlt : r < 103 := by omega
  obtain ⟨m, hm⟩ := hkeven
  have hkcases : k = 2 ∨ k = 4 := by omega
  rcases hkcases with hk2 | hk4
  · rw [hk2] at hk
    have hr35 : r = 35 := by omega
    rw [hr35] at hrprime
    norm_num at hrprime
  · rw [hk4] at hk
    have hr69 : r = 69 := by omega
    rw [hr69] at hrprime
    norm_num at hrprime

lemma q13_pred_lower_191_of_ell_eq19 {r : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (h19pred : 19 ∣ r - 1) : 191 ≤ r := by
  obtain ⟨k, hkpos, hkeven, hk⟩ := even_factor_pred_of_odd_prime hrprime (by omega) (by norm_num) (by norm_num) h19pred
  by_contra hnot
  have hrlt : r < 191 := by omega
  obtain ⟨m, hm⟩ := hkeven
  have hkcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by omega
  rcases hkcases with hk2 | hk4 | hk6 | hk8
  · rw [hk2] at hk
    have hr39 : r = 39 := by omega
    rw [hr39] at hrprime
    norm_num at hrprime
  · rw [hk4] at hk
    have hr77 : r = 77 := by omega
    rw [hr77] at hrprime
    norm_num at hrprime
  · rw [hk6] at hk
    have hr115 : r = 115 := by omega
    rw [hr115] at hrprime
    norm_num at hrprime
  · rw [hk8] at hk
    have hr153 : r = 153 := by omega
    rw [hr153] at hrprime
    norm_num at hrprime

lemma q13_pred_lower_59_of_ell_ge29 {r ℓ : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (hℓprime : ℓ.Prime) (hℓge : 29 ≤ ℓ) (hℓpred : ℓ ∣ r - 1) : 59 ≤ r := by
  obtain ⟨k, hkpos, hkeven, hk⟩ := even_factor_pred_of_odd_prime hrprime (by omega) hℓprime (by omega) hℓpred
  have h2k : 2 ≤ k := by
    have h2dvd : 2 ∣ k := even_iff_two_dvd.mp hkeven
    exact Nat.le_of_dvd hkpos h2dvd
  have hm1ge : 29 * 2 ≤ r - 1 := by
    rw [hk]
    exact Nat.mul_le_mul hℓge h2k
  omega

lemma q13_ell_cases {ℓ : ℕ} (hℓprime : ℓ.Prime) (hℓge : 13 ≤ ℓ)
    (hne13 : ℓ ≠ 13) : ℓ = 17 ∨ ℓ = 19 ∨ ℓ = 23 ∨ 29 ≤ ℓ := by
  by_cases h17 : ℓ = 17
  · exact Or.inl h17
  · by_cases h19 : ℓ = 19
    · exact Or.inr (Or.inl h19)
    · by_cases h23 : ℓ = 23
      · exact Or.inr (Or.inr (Or.inl h23))
      · right; right; right
        by_contra hnot
        have hlt : ℓ < 29 := by omega
        interval_cases ℓ
        all_goals norm_num at *


theorem q13_step4b_offq_strict
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 13 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 13) (hq2s : 13 ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 13 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1)
    (hℓne : ℓ ≠ 13) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a < qConfigValue 13 53 := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hzdrop := psiC_div_le_inv_quad_of_prime_dvd_div hs0 hds hℓprime hℓquot
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  have hcases := q13_ell_cases hℓprime hqℓ hℓne
  rcases hcases with hℓ17 | hℓ19 | hℓ23 | hℓge29
  · subst ℓ
    have hrge : 103 ≤ r := q13_pred_lower_103_of_ell_eq17 hrprime hqr hℓpred
    have hp : Nat.Prime 103 := by norm_num
    have hu : u r a ≤ u 103 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp hrprime hrge)
    have hz : (psiC d : ℚ) / psiC s ≤ 1 / 273 := by
      have hz' := hzdrop
      norm_num at hz'
      exact hz'
    have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
    have huval : u 103 1 = 103 / 10507 := by
      rw [u_prime_one_eq hp]
      norm_num
    rw [huval] at hlecorner
    have hcornerlt : (1 - 103 / 10507 : ℚ) * (1 / 273) + 103 / 10507 <
        qConfigValue 13 53 := by
      rw [qConfigValue_thirteen]
      norm_num
    exact lt_of_le_of_lt hlecorner hcornerlt
  · subst ℓ
    have hrge : 191 ≤ r := q13_pred_lower_191_of_ell_eq19 hrprime hqr hℓpred
    have hp : Nat.Prime 191 := by norm_num
    have hu : u r a ≤ u 191 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp hrprime hrge)
    have hz : (psiC d : ℚ) / psiC s ≤ 1 / 343 := by
      have hz' := hzdrop
      norm_num at hz'
      exact hz'
    have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
    have huval : u 191 1 = 191 / 36291 := by
      rw [u_prime_one_eq hp]
      norm_num
    rw [huval] at hlecorner
    have hcornerlt : (1 - 191 / 36291 : ℚ) * (1 / 343) + 191 / 36291 <
        qConfigValue 13 53 := by
      rw [qConfigValue_thirteen]
      norm_num
    exact lt_of_le_of_lt hlecorner hcornerlt
  · subst ℓ
    have hrge : 47 ≤ r := q13_pred_lower_47 hrprime hqr hℓprime (by norm_num) hℓpred
    have hp : Nat.Prime 47 := by norm_num
    have hu : u r a ≤ u 47 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp hrprime hrge)
    have hz : (psiC d : ℚ) / psiC s ≤ 1 / 507 := by
      have hz' := hzdrop
      norm_num at hz'
      exact hz'
    have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
    have huval : u 47 1 = 47 / 2163 := by
      rw [u_prime_one_eq hp]
      norm_num
    rw [huval] at hlecorner
    have hcornerlt : (1 - 47 / 2163 : ℚ) * (1 / 507) + 47 / 2163 <
        qConfigValue 13 53 := by
      rw [qConfigValue_thirteen]
      norm_num
    exact lt_of_le_of_lt hlecorner hcornerlt
  · have hrge : 59 ≤ r := q13_pred_lower_59_of_ell_ge29 hrprime hqr hℓprime hℓge29 hℓpred
    have hp : Nat.Prime 59 := by norm_num
    have hu : u r a ≤ u 59 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp hrprime hrge)
    have hmono := inv_sq_sub_add_one_le_of_ge_add_two (q := 27) (r := ℓ) (by omega)
    have hmono' := hmono
    norm_num at hmono'
    have hz : (psiC d : ℚ) / psiC s ≤ 1 / 813 := by
      exact hzdrop.trans (by simpa [one_div] using hmono')
    have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
    have huval : u 59 1 = 59 / 3423 := by
      rw [u_prime_one_eq hp]
      norm_num
    rw [huval] at hlecorner
    have hcornerlt : (1 - 59 / 3423 : ℚ) * (1 / 813) + 59 / 3423 <
        qConfigValue 13 53 := by
      rw [qConfigValue_thirteen]
      norm_num
    exact lt_of_le_of_lt hlecorner hcornerlt


theorem q13_case3 (r : ℕ) (hrprime : r.Prime) (hqr : 13 < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ 13 ≤ ℓ ∧ ℓ ∣ r - 1) :
    hlmF (r : ℚ) ≤ qConfigValue 13 53 := by
  obtain ⟨ℓ, hℓprime, hℓge, hℓpred⟩ := hexp
  have hrge47 : 47 ≤ r := q13_pred_lower_47 hrprime hqr hℓprime hℓge hℓpred
  have hp47 : Nat.Prime 47 := by norm_num
  have hlt1 : hlmF (r : ℚ) < u r 1 := hlmF_lt_u_prime_one hrprime
  have hu47 : u r 1 ≤ u 47 1 := u_prime_one_antitone hp47 hrprime hrge47
  have huval : u 47 1 = 47 / 2163 := by
    rw [u_prime_one_eq hp47]
    norm_num
  have hnum : (47 / 2163 : ℚ) < qConfigValue 13 53 := by
    rw [qConfigValue_thirteen]
    norm_num
  linarith

theorem q13_u_upper_at_q {r a : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (h13pred : 13 ∣ r - 1) (ha : 0 < a) :
    u r a ≤ u 53 1 := by
  have hp53 : Nat.Prime 53 := by norm_num
  have hrge53 : 53 ≤ r := q13_pred_lower_53_of_ell_eq hrprime hqr h13pred
  exact (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp53 hrprime hrge53)

theorem q13_u_upper_eq_at_q {r a : ℕ} (hrprime : r.Prime) (hqr : 13 < r)
    (h13pred : 13 ∣ r - 1) (ha : 0 < a)
    (heq : u r a = u 53 1) : r = 53 ∧ a = 1 := by
  have hp53 : Nat.Prime 53 := by norm_num
  have hrge53 : 53 ≤ r := q13_pred_lower_53_of_ell_eq hrprime hqr h13pred
  have ha1 : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hr53 : u r 1 ≤ u 53 1 := u_prime_one_antitone hp53 hrprime hrge53
  have hura1 : u r a = u r 1 := by
    apply le_antisymm ha1
    rw [heq]
    exact hr53
  have hr1eq : u r 1 = u 53 1 := by
    rw [← hura1, heq]
  have hrval : r = 53 := by
    by_contra hne
    have hgt : 53 < r := by omega
    have hstrict := u_prime_one_strict_anti hp53 hrprime hgt
    rw [hr1eq] at hstrict
    exact (lt_irrefl (u 53 1)) hstrict
  have haval : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have hstrict := u_prime_pow_lt_one_of_two_le hrprime ha2
    exact (ne_of_lt hstrict) hura1
  exact ⟨hrval, haval⟩

theorem q13_step4b
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 13 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 13) (hq2s : 13 ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 13 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ qConfigValue 13 53 := by
  by_cases hℓ13 : ℓ = 13
  · subst ℓ
    have hq13 : Nat.Prime 13 := by norm_num
    have hu : u r a ≤ u 53 1 := q13_u_upper_at_q hrprime hqr hℓpred ha
    have hz : (psiC d : ℚ) / psiC s ≤ (psiC 13 : ℚ) / psiC (13 ^ 2) :=
      sg_z_bound hq13 (by norm_num) hsodd hsmin hq2s hds hdne
    have hu1 : u r a ≤ 1 := u_le_one hrprime ha
    have hzm1 : (psiC 13 : ℚ) / psiC (13 ^ 2) ≤ 1 := (sg_zmax_lt_one hq13).le
    rw [qConfigValue]
    exact linear_combination_le_corner hu hu1 hz hzm1
  · exact (q13_step4b_offq_strict r a s d ℓ hrprime hqr ha hsodd hsmin hq2s
      hds hdne hℓprime hqℓ hℓquot hℓpred hℓ13).le


/-- Positivity of the `q = 13` configuration constant. -/
theorem q13_bound_pos : 0 < qConfigValue 13 53 := by
  rw [qConfigValue_thirteen]
  norm_num

/-- The v3 numerical bundle at `q = 13`. -/
theorem q13_hypotheses : Q2HypothesesV3 13 (qConfigValue 13 53) where
  q_prime := by norm_num
  q_ge_five := by norm_num
  c_pos := q13_bound_pos
  step1 := fun r hrprime hqr => q13_step1 r hrprime hqr
  nonnormal := q13_nonnormal
  case3 := fun r hrprime hqr hexp => q13_case3 r hrprime hqr hexp
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      q13_step4b r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
        hℓprime hqℓ hℓquot hℓpred

/-- The v3 equality bundle at `(q,p) = (13,53)`. -/
theorem q13_equality_hypotheses :
    Q2EqualityHypothesesV3 13 53 (qConfigValue 13 53) where
  base := q13_hypotheses
  p_prime := by norm_num
  q_dvd_p_sub_one := by norm_num
  c_eq_config := rfl
  u_max_pos := sg_u_prime_one_pos (by norm_num)
  u_max_lt_one := sg_u_prime_one_lt_one (by norm_num)
  z_max_lt_one := sg_zmax_lt_one (by norm_num)
  u_upper_at_q := fun r a hrprime hqr hqpred ha =>
    q13_u_upper_at_q hrprime hqr hqpred ha
  u_upper_eq_at_q := fun r a hrprime hqr hqpred ha heq =>
    q13_u_upper_eq_at_q hrprime hqr hqpred ha heq
  z_upper := fun s d hsodd hsmin hq2s hds hdne =>
    sg_z_bound (by norm_num) (by norm_num) hsodd hsmin hq2s hds hdne
  z_upper_eq := fun s d hsodd hsmin hq2s hds hdne heq =>
    sg_z_bound_eq (by norm_num) (by norm_num) hsodd hsmin hq2s hds hdne heq
  step4b_offq_strict := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred hne =>
      q13_step4b_offq_strict r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
        hℓprime hqℓ hℓquot hℓpred hne

universe u

/-- The sharp `q = 13` bound and its equality classification. -/
theorem q13_sharp (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 13 →
    169 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ qConfigValue 13 53 ∧
      (psiRatio G = qConfigValue 13 53 ↔ IsCyclicPrimePowerExtremalAt 13 53 G) := by
  intro hodd hqmin hq2 hnn
  have hq2' : 13 ^ 2 ∣ Fintype.card G := by
    norm_num at hq2 ⊢
    exact hq2
  exact ⟨parametric_bound_v3 q13_hypotheses G hodd hqmin hq2' hnn,
    cyclicPrimePower_equality_iff_at_v3 q13_equality_hypotheses G hodd hqmin hq2' hnn⟩

/-- The `q = 13` bound is attained by the standard kernel-order-`13`
configuration `C₅₃ ⋊ C₁₆₉`. -/
theorem q13_attained :
    ∃ E : CyclicPrimePowerConfig 53 13,
      Nat.card E.action.ker = 13 ∧
        ¬ 2 ∣ Fintype.card E.group ∧
        (Fintype.card E.group).minFac = 13 ∧
        169 ∣ Fintype.card E.group ∧
        ¬ Group.IsNilpotent E.group ∧
        psiRatio E.group = qConfigValue 13 53 := by
  have hp : Nat.Prime 53 := by norm_num
  have hq : Nat.Prime 13 := by norm_num
  have hqdiv : 13 ∣ 53 - 1 := by norm_num
  obtain ⟨E⟩ := exists_cyclicPrimePowerConfig hp hq hqdiv
  obtain ⟨hoddE, hminE, hq2E, hnnE⟩ := E.group_in_scope hp hq (by norm_num) hqdiv
  refine ⟨E, card_cyclicPrimePowerAction_ker hq E.alpha E.alpha_order,
    hoddE, hminE, ?_, hnnE, ?_⟩
  · norm_num at hq2E ⊢
    exact hq2E
  · exact E.psiRatio_group_formula hp hq hqdiv

end PsiQ2
