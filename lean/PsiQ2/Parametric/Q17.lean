import PsiQ2.Parametric.Q13
import Mathlib.Tactic.NormNum.Prime

/-!
# The `q = 17` switched-case bound

For `q = 17`, the largest numerical value is not the standard cyclic
prime-power configuration value.  This module proves the v3 numerical bundle
at the switched constant `25945 / 1096641` and derives the corresponding
upper bound.  The equality classification is not asserted here.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- The switched `q = 17` constant, attained numerically at
`(ell,r,a) = (23,47,1)`. -/
def q17Bound : ℚ := 25945 / 1096641

theorem q17_nonnormal :
    1 / ((17 : ℚ) ^ 2 + 3 * 17 + 3) + ((17 : ℚ) + 1) ^ 2 / (17 : ℚ) ^ 4 <
      q17Bound := by
  rw [q17Bound]
  norm_num

theorem q17_step1 (r : ℕ) (hrprime : r.Prime) (hqr : 17 < r) :
    ((r : ℚ) + 1) < 4 * 17 * (r : ℚ) * q17Bound := by
  rw [q17Bound]
  have hrge19 : 19 ≤ r := by
    have hrne2 : r ≠ 2 := by omega
    have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
    obtain ⟨k, hk⟩ := hrodd
    omega
  have hrQ : (19 : ℚ) ≤ r := by exact_mod_cast hrge19
  nlinarith

theorem q17_case3 (r : ℕ) (hrprime : r.Prime) (hqr : 17 < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ 17 ≤ ℓ ∧ ℓ ∣ r - 1) :
    hlmF (r : ℚ) ≤ q17Bound := by
  obtain ⟨ℓ, hℓprime, hℓge, hℓpred⟩ := hexp
  have hrge47 : 47 ≤ r := q13_pred_lower_47 hrprime (by omega) hℓprime (by omega) hℓpred
  have hp47 : Nat.Prime 47 := by norm_num
  have hlt1 : hlmF (r : ℚ) < u r 1 := hlmF_lt_u_prime_one hrprime
  have hu47 : u r 1 ≤ u 47 1 := u_prime_one_antitone hp47 hrprime hrge47
  have huval : u 47 1 = 47 / 2163 := by
    rw [u_prime_one_eq hp47]
    norm_num
  have hnum : (47 / 2163 : ℚ) < q17Bound := by
    rw [q17Bound]
    norm_num
  linarith

lemma q17_pred_lower_139_of_ell_eq23_ne47 {r : ℕ} (hrprime : r.Prime) (hqr : 17 < r)
    (h23pred : 23 ∣ r - 1) (hne47 : r ≠ 47) : 139 ≤ r := by
  obtain ⟨k, hkpos, hkeven, hk⟩ := even_factor_pred_of_odd_prime hrprime (by omega) (by norm_num) (by norm_num) h23pred
  by_contra hnot
  have hrlt : r < 139 := by omega
  obtain ⟨m, hm⟩ := hkeven
  have hkcases : k = 2 ∨ k = 4 := by omega
  rcases hkcases with hk2 | hk4
  · rw [hk2] at hk
    have hr47 : r = 47 := by omega
    exact hne47 hr47
  · rw [hk4] at hk
    have hr93 : r = 93 := by omega
    rw [hr93] at hrprime
    norm_num at hrprime


theorem q17_step4b
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 17 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 17) (hq2s : 17 ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 17 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ q17Bound := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hzdrop := psiC_div_le_inv_quad_of_prime_dvd_div hs0 hds hℓprime hℓquot
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  by_cases hℓ17 : ℓ = 17
  · subst ℓ
    have hrge : 103 ≤ r := q13_pred_lower_103_of_ell_eq17 hrprime (by omega) hℓpred
    have hp : Nat.Prime 103 := by norm_num
    have hu : u r a ≤ u 103 1 :=
      (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp hrprime hrge)
    have hz : (psiC d : ℚ) / psiC s ≤ (psiC 17 : ℚ) / psiC (17 ^ 2) :=
      sg_z_bound (by norm_num) (by norm_num) hsodd hsmin hq2s hds hdne
    have hlecorner := linear_combination_le_corner hu hu1 hz (by
      exact (sg_zmax_lt_one (by norm_num : Nat.Prime 17)).le)
    have huval : u 103 1 = 103 / 10507 := by
      rw [u_prime_one_eq hp]
      norm_num
    have hzval : (psiC 17 : ℚ) / psiC (17 ^ 2) = 273 / 78881 := by
      rw [sg_z_ratio_eq (by norm_num : Nat.Prime 17)]
      norm_num
    rw [huval, hzval] at hlecorner
    have hcornerlt : (1 - 103 / 10507 : ℚ) * (273 / 78881) + 103 / 10507 <
        q17Bound := by
      rw [q17Bound]
      norm_num
    exact (lt_of_le_of_lt hlecorner hcornerlt).le
  · have hcases := q13_ell_cases hℓprime (by omega) (by omega)
    rcases hcases with h17 | h19 | h23 | hge29
    · exact False.elim (hℓ17 h17)
    · subst ℓ
      have hrge : 191 ≤ r := q13_pred_lower_191_of_ell_eq19 hrprime (by omega) hℓpred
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
          q17Bound := by
        rw [q17Bound]
        norm_num
      exact (lt_of_le_of_lt hlecorner hcornerlt).le
    · subst ℓ
      have hz : (psiC d : ℚ) / psiC s ≤ 1 / 507 := by
        have hz' := hzdrop
        norm_num at hz'
        exact hz'
      by_cases hr47 : r = 47
      · subst r
        have hp : Nat.Prime 47 := by norm_num
        have hu : u 47 a ≤ u 47 1 := u_prime_pow_le_one hp ha
        have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
        have huval : u 47 1 = 47 / 2163 := by
          rw [u_prime_one_eq hp]
          norm_num
        rw [huval] at hlecorner
        have hcornereq : (1 - 47 / 2163 : ℚ) * (1 / 507) + 47 / 2163 =
            q17Bound := by
          rw [q17Bound]
          norm_num
        calc
          (1 - u 47 a) * ((psiC d : ℚ) / psiC s) + u 47 a ≤
              (1 - 47 / 2163 : ℚ) * (1 / 507) + 47 / 2163 := hlecorner
          _ = q17Bound := hcornereq
      · have hrge : 139 ≤ r := q17_pred_lower_139_of_ell_eq23_ne47 hrprime hqr hℓpred hr47
        have hp : Nat.Prime 139 := by norm_num
        have hu : u r a ≤ u 139 1 :=
          (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp hrprime hrge)
        have hlecorner := linear_combination_le_corner hu hu1 hz (by norm_num)
        have huval : u 139 1 = 139 / 19183 := by
          rw [u_prime_one_eq hp]
          norm_num
        rw [huval] at hlecorner
        have hcornerlt : (1 - 139 / 19183 : ℚ) * (1 / 507) + 139 / 19183 <
            q17Bound := by
          rw [q17Bound]
          norm_num
        exact (lt_of_le_of_lt hlecorner hcornerlt).le
    · have hrge : 59 ≤ r := q13_pred_lower_59_of_ell_ge29 hrprime (by omega) hℓprime hge29 hℓpred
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
          q17Bound := by
        rw [q17Bound]
        norm_num
      exact (lt_of_le_of_lt hlecorner hcornerlt).le


/-- Positivity of the switched `q = 17` constant. -/
theorem q17Bound_pos : 0 < q17Bound := by
  rw [q17Bound]
  norm_num

/-- The v3 numerical bundle for the switched `q = 17` constant. -/
theorem q17_hypotheses : Q2HypothesesV3 17 q17Bound where
  q_prime := by norm_num
  q_ge_five := by norm_num
  c_pos := q17Bound_pos
  step1 := fun r hrprime hqr => q17_step1 r hrprime hqr
  nonnormal := q17_nonnormal
  case3 := fun r hrprime hqr hexp => q17_case3 r hrprime hqr hexp
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      q17_step4b r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
        hℓprime hqℓ hℓquot hℓpred

universe u

/-- The upper bound in the first switched case `q = 17`.  No equality
classification is asserted in this theorem. -/
theorem q17_bound (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 17 →
    289 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ 25945 / 1096641 := by
  intro hodd hqmin hq2 hnn
  have hq2' : 17 ^ 2 ∣ Fintype.card G := by
    norm_num at hq2 ⊢
    exact hq2
  change psiRatio G ≤ q17Bound
  exact parametric_bound_v3 q17_hypotheses G hodd hqmin hq2' hnn

end PsiQ2
