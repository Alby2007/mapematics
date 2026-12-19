import PsiQ2.Parametric.ClassificationV3
import PsiQ2.Parametric.SophieGermain
import PsiQ2.General.CyclicPrimeDrop
import Mathlib.Tactic.NormNum.Prime

/-!
# The sharp `q = 7` numerical bundle

This module instantiates the v3 parametric framework at `q = 7` and `p = 29`.
The off-diagonal Step 4b cases use the sharp cyclic drop at the certified prime
divisor of `s / d`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

theorem qConfigValue_seven : qConfigValue 7 29 = 31547 / 569371 := by
  have hp29 : Nat.Prime 29 := by norm_num
  have hq7 : Nat.Prime 7 := by norm_num
  rw [qConfigValue, u_prime_one_eq hp29, sg_z_ratio_eq hq7]
  norm_num

theorem q7_nonnormal :
    1 / ((7 : ℚ) ^ 2 + 3 * 7 + 3) + ((7 : ℚ) + 1) ^ 2 / (7 : ℚ) ^ 4 <
      qConfigValue 7 29 := by
  rw [qConfigValue_seven]
  norm_num

theorem q7_step1 (r : ℕ) (hrprime : r.Prime) (hqr : 7 < r) :
    ((r : ℚ) + 1) < 4 * 7 * (r : ℚ) * qConfigValue 7 29 := by
  rw [qConfigValue_seven]
  have hrge11 : 11 ≤ r := by
    by_contra hltge
    have hlt : r < 11 := by omega
    have hrne2 : r ≠ 2 := by omega
    have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
    obtain ⟨k, hk⟩ := hrodd
    have hr9 : r = 9 := by omega
    have h3dvd : 3 ∣ r := by
      rw [hr9]
      norm_num
    have h3eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrprime).mp h3dvd
    omega
  have hrQ : (11 : ℚ) ≤ r := by exact_mod_cast hrge11
  nlinarith


lemma q7_pred_lower {r ℓ : ℕ} (hrprime : r.Prime) (hqr : 7 < r)
    (hℓprime : ℓ.Prime) (hℓge : 7 ≤ ℓ) (hℓpred : ℓ ∣ r - 1) : 23 ≤ r := by
  by_contra hnot
  have hrlt : r < 23 := by omega
  have hℓle0 : ℓ ≤ r - 1 := Nat.le_of_dvd (by omega) hℓpred
  interval_cases r
  all_goals norm_num at hrprime
  all_goals interval_cases ℓ
  all_goals norm_num at *


theorem q7_case3 (r : ℕ) (hrprime : r.Prime) (hqr : 7 < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ r - 1) :
    hlmF (r : ℚ) ≤ qConfigValue 7 29 := by
  obtain ⟨ℓ, hℓprime, hℓge, hℓpred⟩ := hexp
  have hrge23 : 23 ≤ r := q7_pred_lower hrprime hqr hℓprime hℓge hℓpred
  have hp23 : Nat.Prime 23 := by norm_num
  have hlt1 : hlmF (r : ℚ) < u r 1 := hlmF_lt_u_prime_one hrprime
  have hu23 : u r 1 ≤ u 23 1 := u_prime_one_antitone hp23 hrprime hrge23
  have huval : u 23 1 = 23 / 507 := by
    rw [u_prime_one_eq hp23]
    norm_num
  have hnum : (23 / 507 : ℚ) < qConfigValue 7 29 := by
    rw [qConfigValue_seven]
    norm_num
  linarith


lemma q7_pred_lower_29_of_ell_eq {r : ℕ} (hrprime : r.Prime) (hqr : 7 < r)
    (h7pred : 7 ∣ r - 1) : 29 ≤ r := by
  by_contra hnot
  have hrlt : r < 29 := by omega
  interval_cases r
  all_goals norm_num at *


lemma q7_ell_eq_or_ge13 {ℓ : ℕ} (hℓprime : ℓ.Prime) (hℓge : 7 ≤ ℓ)
    (hne7 : ℓ ≠ 7) : ℓ = 11 ∨ 13 ≤ ℓ := by
  by_cases h11 : ℓ = 11
  · exact Or.inl h11
  · right
    by_contra hnot
    have hlt : ℓ < 13 := by omega
    interval_cases ℓ
    all_goals norm_num at *

lemma q7_pred_lower_29_of_ell_ge13 {r ℓ : ℕ} (hrprime : r.Prime) (hqr : 7 < r)
    (hℓprime : ℓ.Prime) (hℓge : 13 ≤ ℓ) (hℓpred : ℓ ∣ r - 1) : 29 ≤ r := by
  have hℓge7 : 7 ≤ ℓ := by omega
  have hrge23 : 23 ≤ r := q7_pred_lower hrprime hqr hℓprime hℓge7 hℓpred
  by_contra hnot
  have hrlt : r < 29 := by omega
  have hℓle0 : ℓ ≤ r - 1 := Nat.le_of_dvd (by omega) hℓpred
  interval_cases r
  all_goals norm_num at hrprime
  all_goals interval_cases ℓ
  all_goals norm_num at *

theorem q7_step4b_offq_strict
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 7 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 7) (hq2s : 7 ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 7 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1)
    (hℓne : ℓ ≠ 7) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a < qConfigValue 7 29 := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hzdrop := psiC_div_le_inv_quad_of_prime_dvd_div hs0 hds hℓprime hℓquot
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  rcases q7_ell_eq_or_ge13 hℓprime hqℓ hℓne with hℓ11 | hℓge13
  · subst ℓ
    have hrge23 : 23 ≤ r := q7_pred_lower hrprime hqr hℓprime (by norm_num) hℓpred
    have hp23 : Nat.Prime 23 := by norm_num
    have hu : u r a ≤ u 23 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp23 hrprime hrge23)
    have hz : (psiC d : ℚ) / psiC s ≤ 1 / 111 := by
      have hz' := hzdrop
      norm_num at hz'
      exact hz'

    have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
    have huval : u 23 1 = 23 / 507 := by
      rw [u_prime_one_eq hp23]
      norm_num
    rw [huval] at hlecorner
    have hcornerlt : (1 - 23 / 507 : ℚ) * (1 / 111) + 23 / 507 < qConfigValue 7 29 := by
      rw [qConfigValue_seven]
      norm_num
    exact lt_of_le_of_lt hlecorner hcornerlt
  · have hrge29 : 29 ≤ r := q7_pred_lower_29_of_ell_ge13 hrprime hqr hℓprime hℓge13 hℓpred
    have hp29 : Nat.Prime 29 := by norm_num
    have hu : u r a ≤ u 29 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp29 hrprime hrge29)
    have hz111 : (psiC d : ℚ) / psiC s ≤ 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := hzdrop
    have hmono := inv_sq_sub_add_one_le_of_ge_add_two (q := 11) (r := ℓ) (by omega)
    have hmono' := hmono
    norm_num at hmono'
    have hz : (psiC d : ℚ) / psiC s ≤ 1 / 157 := by
      exact hz111.trans (by simpa [one_div] using hmono')

    have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
    have huval : u 29 1 = 29 / 813 := by
      rw [u_prime_one_eq hp29]
      norm_num
    rw [huval] at hlecorner
    have hcornerlt : (1 - 29 / 813 : ℚ) * (1 / 157) + 29 / 813 < qConfigValue 7 29 := by
      rw [qConfigValue_seven]
      norm_num
    exact lt_of_le_of_lt hlecorner hcornerlt


theorem q7_u_upper_at_q {r a : ℕ} (hrprime : r.Prime) (hqr : 7 < r)
    (h7pred : 7 ∣ r - 1) (ha : 0 < a) :
    u r a ≤ u 29 1 := by
  have hp29 : Nat.Prime 29 := by norm_num
  have hrge29 : 29 ≤ r := q7_pred_lower_29_of_ell_eq hrprime hqr h7pred
  exact (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp29 hrprime hrge29)

theorem q7_u_upper_eq_at_q {r a : ℕ} (hrprime : r.Prime) (hqr : 7 < r)
    (h7pred : 7 ∣ r - 1) (ha : 0 < a)
    (heq : u r a = u 29 1) : r = 29 ∧ a = 1 := by
  have hp29 : Nat.Prime 29 := by norm_num
  have hrge29 : 29 ≤ r := q7_pred_lower_29_of_ell_eq hrprime hqr h7pred
  have ha1 : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hr29 : u r 1 ≤ u 29 1 := u_prime_one_antitone hp29 hrprime hrge29
  have hura1 : u r a = u r 1 := by
    apply le_antisymm ha1
    rw [heq]
    exact hr29
  have hr1eq : u r 1 = u 29 1 := by
    rw [← hura1, heq]
  have hrval : r = 29 := by
    by_contra hne
    have hgt : 29 < r := by omega
    have hstrict := u_prime_one_strict_anti hp29 hrprime hgt
    rw [hr1eq] at hstrict
    exact (lt_irrefl (u 29 1)) hstrict
  have haval : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have hstrict := u_prime_pow_lt_one_of_two_le hrprime ha2
    exact (ne_of_lt hstrict) hura1
  exact ⟨hrval, haval⟩

theorem q7_step4b
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 7 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 7) (hq2s : 7 ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 7 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ qConfigValue 7 29 := by
  by_cases hℓ7 : ℓ = 7
  · subst ℓ
    have hq7 : Nat.Prime 7 := by norm_num
    have hu : u r a ≤ u 29 1 := q7_u_upper_at_q hrprime hqr hℓpred ha
    have hz : (psiC d : ℚ) / psiC s ≤ (psiC 7 : ℚ) / psiC (7 ^ 2) :=
      sg_z_bound hq7 (by norm_num) hsodd hsmin hq2s hds hdne
    have hu1 : u r a ≤ 1 := u_le_one hrprime ha
    have hzm1 : (psiC 7 : ℚ) / psiC (7 ^ 2) ≤ 1 := (sg_zmax_lt_one hq7).le
    rw [qConfigValue]
    exact linear_combination_le_corner hu hu1 hz hzm1
  · exact (q7_step4b_offq_strict r a s d ℓ hrprime hqr ha hsodd hsmin hq2s
      hds hdne hℓprime hqℓ hℓquot hℓpred hℓ7).le


/-- Positivity of the `q = 7` configuration constant. -/
theorem q7_bound_pos : 0 < qConfigValue 7 29 := by
  rw [qConfigValue_seven]
  norm_num

/-- The v3 numerical bundle at `q = 7`. -/
theorem q7_hypotheses : Q2HypothesesV3 7 (qConfigValue 7 29) where
  q_prime := by norm_num
  q_ge_five := by norm_num
  c_pos := q7_bound_pos
  step1 := fun r hrprime hqr => q7_step1 r hrprime hqr
  nonnormal := q7_nonnormal
  case3 := fun r hrprime hqr hexp => q7_case3 r hrprime hqr hexp
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      q7_step4b r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
        hℓprime hqℓ hℓquot hℓpred

/-- The v3 equality bundle at `(q,p) = (7,29)`. -/
theorem q7_equality_hypotheses :
    Q2EqualityHypothesesV3 7 29 (qConfigValue 7 29) where
  base := q7_hypotheses
  p_prime := by norm_num
  q_dvd_p_sub_one := by norm_num
  c_eq_config := rfl
  u_max_pos := sg_u_prime_one_pos (by norm_num)
  u_max_lt_one := sg_u_prime_one_lt_one (by norm_num)
  z_max_lt_one := sg_zmax_lt_one (by norm_num)
  u_upper_at_q := fun r a hrprime hqr hqpred ha =>
    q7_u_upper_at_q hrprime hqr hqpred ha
  u_upper_eq_at_q := fun r a hrprime hqr hqpred ha heq =>
    q7_u_upper_eq_at_q hrprime hqr hqpred ha heq
  z_upper := fun s d hsodd hsmin hq2s hds hdne =>
    sg_z_bound (by norm_num) (by norm_num) hsodd hsmin hq2s hds hdne
  z_upper_eq := fun s d hsodd hsmin hq2s hds hdne heq =>
    sg_z_bound_eq (by norm_num) (by norm_num) hsodd hsmin hq2s hds hdne heq
  step4b_offq_strict := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred hne =>
      q7_step4b_offq_strict r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
        hℓprime hqℓ hℓquot hℓpred hne

universe u

/-- The sharp `q = 7` bound and its equality classification. -/
theorem q7_sharp (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 7 →
    49 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ qConfigValue 7 29 ∧
      (psiRatio G = qConfigValue 7 29 ↔ IsCyclicPrimePowerExtremalAt 7 29 G) := by
  intro hodd hqmin hq2 hnn
  have hq2' : 7 ^ 2 ∣ Fintype.card G := by
    norm_num at hq2 ⊢
    exact hq2
  exact ⟨parametric_bound_v3 q7_hypotheses G hodd hqmin hq2' hnn,
    cyclicPrimePower_equality_iff_at_v3 q7_equality_hypotheses G hodd hqmin hq2' hnn⟩

/-- The `q = 7` bound is attained by the standard kernel-order-`7`
configuration `C₂₉ ⋊ C₄₉`. -/
theorem q7_attained :
    ∃ E : CyclicPrimePowerConfig 29 7,
      Nat.card E.action.ker = 7 ∧
        ¬ 2 ∣ Fintype.card E.group ∧
        (Fintype.card E.group).minFac = 7 ∧
        49 ∣ Fintype.card E.group ∧
        ¬ Group.IsNilpotent E.group ∧
        psiRatio E.group = qConfigValue 7 29 := by
  have hp : Nat.Prime 29 := by norm_num
  have hq : Nat.Prime 7 := by norm_num
  have hqdiv : 7 ∣ 29 - 1 := by norm_num
  obtain ⟨E⟩ := exists_cyclicPrimePowerConfig hp hq hqdiv
  obtain ⟨hoddE, hminE, hq2E, hnnE⟩ := E.group_in_scope hp hq (by norm_num) hqdiv
  refine ⟨E, card_cyclicPrimePowerAction_ker hq E.alpha E.alpha_order,
    hoddE, hminE, ?_, hnnE, ?_⟩
  · norm_num at hq2E ⊢
    exact hq2E
  · exact E.psiRatio_group_formula hp hq hqdiv

end PsiQ2
