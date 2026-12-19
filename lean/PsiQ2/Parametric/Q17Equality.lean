import PsiQ2.Parametric.Q17
import PsiQ2.Parametric.PrimePrimeClassification

/-!
# Equality classification for the switched `q = 17` case
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

lemma inv_psiC_twenty_three : (1 : ℚ) / psiC 23 = 1 / 507 := by
  rw [psiC_prime_rat (by norm_num : Nat.Prime 23)]
  norm_num

lemma inv_quad_twenty_three : (1 : ℚ) / ((23 : ℚ) ^ 2 - 23 + 1) = 1 / 507 := by
  norm_num

lemma inv_psiC_twenty_three_lt_one : (1 : ℚ) / psiC 23 < 1 := by
  rw [inv_psiC_twenty_three]
  norm_num

theorem q17_u_upper_at_23 {r a : ℕ} (hrprime : r.Prime) (hqr : 17 < r)
    (h23pred : 23 ∣ r - 1) (ha : 0 < a) :
    u r a ≤ u 47 1 := by
  have hp47 : Nat.Prime 47 := by norm_num
  have hrge47 : 47 ≤ r := q13_pred_lower_47 hrprime (by omega : 13 < r) (by norm_num : Nat.Prime 23) (by norm_num) h23pred
  exact (u_prime_pow_le_one hrprime ha).trans (u_prime_one_antitone hp47 hrprime hrge47)

theorem q17_z_upper_at_23 :
    ∀ (s d : ℕ), Odd s → s.minFac = 17 → 17 ^ 2 ∣ s → d ∣ s → d ≠ s →
      23 ∣ s / d → (psiC d : ℚ) / psiC s ≤ 1 / psiC 23 := by
  intro s d hsodd hsmin hq2 hdvd hdne h23
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have h := psiC_div_le_inv_quad_of_prime_dvd_div hs0 hdvd (by norm_num : Nat.Prime 23) h23
  rw [inv_psiC_twenty_three, ← inv_quad_twenty_three]
  exact h

theorem q17_z_upper_eq_at_23 :
    ∀ (s d : ℕ), Odd s → s.minFac = 17 → 17 ^ 2 ∣ s → d ∣ s → d ≠ s →
      23 ∣ s / d → (psiC d : ℚ) / psiC s = 1 / psiC 23 →
      s.factorization 23 = 1 ∧ d * 23 = s := by
  intro s d hsodd hsmin hq2 hdvd hdne h23 heq
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  rw [inv_psiC_twenty_three, ← inv_quad_twenty_three] at heq
  exact psiC_div_eq_inv_quad_of_prime_dvd_div hs0 hdvd (by norm_num : Nat.Prime 23) h23 heq

theorem q17_u_upper_eq_at_23 {r a : ℕ} (hrprime : r.Prime) (hqr : 17 < r)
    (h23pred : 23 ∣ r - 1) (ha : 0 < a)
    (heq : u r a = u 47 1) : r = 47 ∧ a = 1 := by
  have hp47 : Nat.Prime 47 := by norm_num
  have hrge47 : 47 ≤ r := q13_pred_lower_47 hrprime (by omega : 13 < r) (by norm_num : Nat.Prime 23) (by norm_num) h23pred
  have ha1 : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hr47 : u r 1 ≤ u 47 1 := u_prime_one_antitone hp47 hrprime hrge47
  have hura1 : u r a = u r 1 := by
    apply le_antisymm ha1
    rw [heq]
    exact hr47
  have hr1eq : u r 1 = u 47 1 := by
    rw [← hura1, heq]
  have hrval : r = 47 := by
    by_contra hne
    have hgt : 47 < r := by omega
    have hstrict := u_prime_one_strict_anti hp47 hrprime hgt
    rw [hr1eq] at hstrict
    exact (lt_irrefl (u 47 1)) hstrict
  have haval : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have hstrict := u_prime_pow_lt_one_of_two_le hrprime ha2
    exact (ne_of_lt hstrict) hura1
  exact ⟨hrval, haval⟩


/-- The strict off-target Step 4b estimate for the switched `q = 17`
configuration. -/
theorem q17_step4b_off_target_strict
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 17 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 17) (hq2s : 17 ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 17 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1)
    (hne23 : ℓ ≠ 23) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a < q17Bound := by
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
    exact lt_of_le_of_lt hlecorner hcornerlt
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
      exact lt_of_le_of_lt hlecorner hcornerlt
    · exact False.elim (hne23 h23)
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
      exact lt_of_le_of_lt hlecorner hcornerlt

/-- The equality numerical bundle for the switched prime-prime configuration. -/
theorem q17_primePrime_equality_hypotheses :
    PrimePrimeEqualityHypothesesV3 17 23 47 q17Bound where
  base := q17_hypotheses
  ell_prime := by norm_num
  p_prime := by norm_num
  q_lt_ell := by norm_num
  ell_dvd_p_sub_one := by norm_num
  c_eq_config := by
    rw [q17Bound]
    have huval : u 47 1 = 47 / 2163 := by
      rw [u_prime_one_eq (by norm_num : Nat.Prime 47)]
      norm_num
    rw [huval, inv_psiC_twenty_three]
    norm_num
  u_max_pos := sg_u_prime_one_pos (by norm_num : Nat.Prime 47)
  u_max_lt_one := sg_u_prime_one_lt_one (by norm_num : Nat.Prime 47)
  z_max_lt_one := inv_psiC_twenty_three_lt_one
  u_upper_at_ell := fun r a hrprime hqr hdvd ha =>
    q17_u_upper_at_23 hrprime hqr hdvd ha
  u_upper_eq_at_ell := fun r a hrprime hqr hdvd ha heq =>
    q17_u_upper_eq_at_23 hrprime hqr hdvd ha heq
  z_upper := fun s d hsodd hsmin hq2 hdvd hdne h23 =>
    q17_z_upper_at_23 s d hsodd hsmin hq2 hdvd hdne h23
  z_upper_eq := fun s d hsodd hsmin hq2 hdvd hdne h23 heq =>
    q17_z_upper_eq_at_23 s d hsodd hsmin hq2 hdvd hdne h23 heq
  step4b_off_target_strict := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2 hdvd hdne
    hℓprime hqℓ hℓquot hℓpred hne =>
      q17_step4b_off_target_strict r a s d ℓ hrprime hqr ha hsodd hsmin hq2 hdvd hdne
        hℓprime hqℓ hℓquot hℓpred hne


universe u

/-- The sharp bound and equality classification in the first switched case
`q = 17`. -/
theorem q17_sharp (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 17 →
    289 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ 25945 / 1096641 ∧
      (psiRatio G = 25945 / 1096641 ↔ IsPrimePrimeExtremalAt 23 47 G) := by
  intro hodd hqmin hq2 hnn
  have hb := q17_bound G hodd hqmin hq2 hnn
  have hq2' : 17 ^ 2 ∣ Fintype.card G := by
    norm_num at hq2 ⊢
    exact hq2
  have hiff := primePrime_equality_iff_at q17_primePrime_equality_hypotheses G
    hodd hqmin hq2' hnn
  change psiRatio G ≤ q17Bound at hb
  change psiRatio G = q17Bound ↔ IsPrimePrimeExtremalAt 23 47 G at hiff
  rw [q17Bound] at hb hiff
  exact ⟨hb, hiff⟩



/-- The switched `q = 17` bound is attained by the faithful prime-prime
configuration times `C_{289}`. -/
theorem q17_attained :
    ∃ E : PrimePrimeConfig 23 47,
      Nat.card E.action.ker = 1 ∧
        ¬ 2 ∣ Fintype.card (E.group × cyclicZMod 289) ∧
        (Fintype.card (E.group × cyclicZMod 289)).minFac = 17 ∧
        289 ∣ Fintype.card (E.group × cyclicZMod 289) ∧
        ¬ Group.IsNilpotent (E.group × cyclicZMod 289) ∧
        psiRatio (E.group × cyclicZMod 289) = 25945 / 1096641 := by
  have hp : Nat.Prime 47 := by norm_num
  have hl : Nat.Prime 23 := by norm_num
  have hdiv : 23 ∣ 47 - 1 := by norm_num
  obtain ⟨E⟩ := exists_primePrimeConfig hp hl hdiv
  haveI : NeZero 289 := ⟨by norm_num⟩
  have hcard : Fintype.card (E.group × cyclicZMod 289) = 312409 := by
    rw [Fintype.card_prod, E.card_group]
    have hm : Fintype.card (cyclicZMod 289) = 289 := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod 289
    rw [hm]
  have hodd : ¬ 2 ∣ Fintype.card (E.group × cyclicZMod 289) := by
    rw [hcard]
    norm_num
  have hmin : (Fintype.card (E.group × cyclicZMod 289)).minFac = 17 := by
    rw [hcard]
    norm_num
  have hq2 : 289 ∣ Fintype.card (E.group × cyclicZMod 289) := by
    rw [hcard]
    norm_num
  have hnnbase : ¬ Group.IsNilpotent E.group := E.not_nilpotent_group hp hl hdiv
  have hnn : ¬ Group.IsNilpotent (E.group × cyclicZMod 289) := by
    intro hnil
    have hproj : Function.Surjective (MonoidHom.fst E.group (cyclicZMod 289)) := by
      intro x
      exact ⟨(x, 1), rfl⟩
    exact hnnbase (Group.nilpotent_of_surjective _ hproj)
  have hker : Nat.card E.action.ker = 1 := by
    change Nat.card (cyclicAutAction E.alpha E.alpha_pow_ell).ker = 1
    rw [card_cyclicAutAction_ker hl.ne_zero hl E.alpha E.alpha_pow_ell E.alpha_order]
  refine ⟨E, hker, hodd, hmin, hq2, hnn, ?_⟩
  have hext : IsPrimePrimeExtremalAt 23 47 (E.group × cyclicZMod 289) := by
    refine ⟨289, by norm_num, ?_, E, ⟨MulEquiv.refl _⟩⟩
    norm_num
  have hpsi := psiRatio_eq_of_isPrimePrimeExtremalAt q17_primePrime_equality_hypotheses
    (E.group × cyclicZMod 289) hext
  change psiRatio (E.group × cyclicZMod 289) = q17Bound at hpsi
  rw [q17Bound] at hpsi
  exact hpsi

end PsiQ2
