import PsiQ2.Parametric.PrimePrimeClassification
import PsiQ2.GeneralQ.MaximalHypotheses

/-!
# Unified equality classification for general `q`

This module routes equality at a maximal configuration value to whichever of
the two configuration shapes is responsible for the certified cyclic drop.
Ties between configurations are therefore handled without choosing a unique
maximiser in advance.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- Equality of the prime-power `u` ratio with the exponent-one ratio forces
the exponent to be one. -/
lemma eq_one_of_u_prime_pow_eq_u_prime_one {r a : ℕ}
    (hr : r.Prime) (ha : 0 < a) (heq : u r a = u r 1) : a = 1 := by
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  have hlt : u r a < u r 1 := u_prime_pow_lt_one_of_two_le hr ha2
  linarith

/-- The one-prime cyclic drop bound with denominator written as `psiC ℓ`. -/
lemma psiC_div_le_inv_psiC_of_prime_dvd_div {s d ℓ : ℕ}
    (hs0 : s ≠ 0) (hdvd : d ∣ s)
    (hℓprime : ℓ.Prime) (hℓdvd : ℓ ∣ s / d) :
    (psiC d : ℚ) / psiC s ≤ 1 / (psiC ℓ : ℚ) := by
  have hzquad := psiC_div_le_inv_quad_of_prime_dvd_div hs0 hdvd hℓprime hℓdvd
  have hpsieq : (psiC ℓ : ℚ) = (ℓ : ℚ) ^ 2 - ℓ + 1 := psiC_prime_rat hℓprime
  rw [hpsieq]
  exact hzquad

/-- Equality in the one-prime cyclic drop, with denominator written as
`psiC ℓ`. -/
lemma factorization_eq_one_and_mul_of_psiC_div_eq_inv_psiC {s d ℓ : ℕ}
    (hs0 : s ≠ 0) (hdvd : d ∣ s)
    (hℓprime : ℓ.Prime) (hℓdvd : ℓ ∣ s / d)
    (heq : (psiC d : ℚ) / psiC s = 1 / (psiC ℓ : ℚ)) :
    s.factorization ℓ = 1 ∧ d * ℓ = s := by
  have hpsieq : (psiC ℓ : ℚ) = (ℓ : ℚ) ^ 2 - ℓ + 1 := psiC_prime_rat hℓprime
  rw [hpsieq] at heq
  exact psiC_div_eq_inv_quad_of_prime_dvd_div hs0 hdvd hℓprime hℓdvd heq

universe u

/-- The unified extremal shapes for a general smallest prime `q`: either the
cyclic prime-power configuration or the faithful prime-prime configuration,
each allowing the usual coprime cyclic factor. -/
def IsGeneralQExtremal (q : ℕ) (c : ℚ) (G : Type u) [Group G] : Prop :=
  (∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ c = qConfigValue q p ∧
      IsCyclicPrimePowerExtremalAt q p G) ∨
    (∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧
      c = sgConfigValue ℓ p ∧ IsPrimePrimeExtremalAt ℓ p G)

/-- **Unified Step 4b equality forcing.**  In the noncentralising case,
equality to a maximal configuration value forces the certified drop itself to
be a maximising configuration, and produces the corresponding one of the two
extremal shapes. -/
theorem step4b_eq_generalQ_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hc : IsConfigMax q c)
    {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hproper : centralizerIn P F ≠ ⊤)
    (heq : psiRatio G = c) :
    IsGeneralQExtremal q c G := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hratio : psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
    dsimp [Z]
    exact psiRatio_eq_centralizer_ratio_form (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hcardPpow : Fintype.card P = r ^ a := by
    have hnat : Nat.card P = r ^ a := hcard
    simpa [Nat.card_eq_fintype_card] using hnat
  have hu0 : 0 ≤ (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨ℓ, hℓprime, hℓidx, hℓpred⟩ :=
    exists_prime_dvd_index_centralizerIn_and_dvd_pred
      (P := P) (F := F) hrprime ha hcard hcop hproper
  have hidxdvd : Z.index ∣ Fintype.card F := by
    have h := Z.index_dvd_card
    simpa [Nat.card_eq_fintype_card] using h
  have hidxeq : Z.index = Fintype.card F / Fintype.card Z := by
    have h := Subgroup.index_eq_card_div Z
    simpa [Nat.card_eq_fintype_card] using h
  have hℓquot : ℓ ∣ Fintype.card F / Fintype.card Z := by
    rwa [hidxeq] at hℓidx
  have hℓdvdF : ℓ ∣ Fintype.card F := hℓidx.trans hidxdvd
  have hminFft : (Fintype.card F).minFac = q := by
    simpa [Nat.card_eq_fintype_card] using hminF
  have hqleℓ : q ≤ ℓ := by
    have hm := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvdF
    rw [hminFft] at hm
    exact hm
  have hz0 : 0 ≤ (psi Z : ℚ) / psiC (Fintype.card F) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFnonneg : (0 : ℚ) ≤ psiC (Fintype.card F) := hdenFpos.le
  have hcycbound : (psi F : ℚ) / psiC (Fintype.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := aaiStatement_proved
    have hAAIQ : (psi F : ℚ) ≤ psiC (Fintype.card F) := by
      exact_mod_cast hAAI
    exact (div_le_one hdenFpos).mpr hAAIQ
  have hzZ : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := by
    have hAAI : psi Z ≤ psiC (Fintype.card Z) := aaiStatement_proved
    have hAAIQ : (psi Z : ℚ) ≤ psiC (Fintype.card Z) := by
      exact_mod_cast hAAI
    exact div_le_div_of_nonneg_right hAAIQ hdenFnonneg
  have hcardZdvd : Fintype.card Z ∣ Fintype.card F := by
    have h := Subgroup.card_subgroup_dvd_card Z
    simpa [Nat.card_eq_fintype_card] using h
  have hcardZne : Fintype.card Z ≠ Fintype.card F := by
    intro heqc
    have hnat : Nat.card Z = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using heqc
    exact hproper (Subgroup.eq_top_of_card_eq Z hnat)
  have hsodd : Odd (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hoddF
  have hq2s : q ^ 2 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using hq2F
  have hucard : (Fintype.card P : ℚ) / psiC (Fintype.card P) = u r a := by
    rw [u, ← hcardPpow]
  have hu : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ u r 1 := by
    have hub := u_prime_pow_le_one hrprime ha
    rw [u] at hub
    rwa [← hcardPpow] at hub
  have huZ : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  have hcoefnonneg : 0 ≤ 1 - u r a := sub_nonneg.mpr hu1
  have hzpart : (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) ≤
      (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) :=
    mul_le_mul_of_nonneg_left hzZ hcoefnonneg
  have hvpart : u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤ u r a * 1 := by
    exact mul_le_mul_of_nonneg_left hcycbound (u_nonneg r a)
  have hactualleZ :
      (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
          u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤
        (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
          u r a := by
    calc
      (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
          u r a * ((psi F : ℚ) / psiC (Fintype.card F))
          ≤ (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
              u r a * 1 := add_le_add hzpart hvpart
      _ = (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
            u r a := by rw [mul_one]
  have hactual_eq_c :
      (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
          u r a * ((psi F : ℚ) / psiC (Fintype.card F)) = c := by
    rw [← hucard, ← hratio, heq]
  rcases eq_or_lt_of_le hqleℓ with hℓq | hqℓlt
  · subst ℓ
    have hzb : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤
        (psiC q : ℚ) / psiC (q ^ 2) :=
      sg_z_bound hqprime hqodd hsodd hminFft hq2s hcardZdvd hcardZne
    have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤
        (psiC q : ℚ) / psiC (q ^ 2) := hzZ.trans hzb
    have hcornerleZ :
        (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
            u r a ≤
          (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 :=
      linear_combination_le_corner huZ hu1 hzb (sg_zmax_lt_one hqprime).le
    have hactuallecorner :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤
          (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 :=
      hactualleZ.trans hcornerleZ
    have hconfval : IsGeneralQConfigurationValue q (qConfigValue q r) :=
      Or.inl ⟨r, hrprime, hℓpred, rfl⟩
    have hcornermax0 : qConfigValue q r ≤ c := hc.2 _ hconfval
    have hcornermax :
        (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 ≤ c := by
      rw [← qConfigValue]
      exact hcornermax0
    have hclecorner :
        c ≤ (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 := by
      rw [← hactual_eq_c]
      exact hactuallecorner
    have hcorner_eq_c :
        (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 = c :=
      le_antisymm hcornermax hclecorner
    have heqcorner :
        (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi Z : ℚ) / psiC (Fintype.card F)) +
          ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi F : ℚ) / psiC (Fintype.card F)) =
          (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 := by
      calc
        (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi Z : ℚ) / psiC (Fintype.card F)) +
          ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi F : ℚ) / psiC (Fintype.card F)) = psiRatio G := hratio.symm
        _ = c := heq
        _ = (1 - u r 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u r 1 :=
          hcorner_eq_c.symm
    obtain ⟨hueq, hzeq, hceq⟩ := linear_combination_eq_corner hu0 hu hz0 hz hcycbound
      (sg_u_prime_one_pos hrprime) (sg_u_prime_one_lt_one hrprime)
      (sg_zmax_lt_one hqprime) heqcorner
    have hueqra : u r a = u r 1 := by
      rw [u]
      rw [← hcardPpow]
      exact hueq
    have ha1 : a = 1 := eq_one_of_u_prime_pow_eq_u_prime_one hrprime ha hueqra
    subst a
    have hcardPr : Nat.card P = r := by
      rw [hcard, pow_one]
    have hpsiFeq : psi F = psiC (Fintype.card F) := by
      have hdenne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
      have h := hceq
      field_simp at h
      have hcast : (psi F : ℚ) = psiC (Fintype.card F) := by linarith
      exact_mod_cast hcast
    have hcycF : IsCyclic F := by
      apply isCyclic_of_psiC_le_psi
      exact hpsiFeq.symm.le
    have hzCeq : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) =
        (psiC q : ℚ) / psiC (q ^ 2) :=
      le_antisymm hzb (hzeq ▸ hzZ)
    obtain ⟨hfactq, hZq⟩ := sg_z_bound_eq hqprime hqodd hsodd hminFft hq2s
      hcardZdvd hcardZne hzCeq
    have hfactqnat : (Nat.card F).factorization q = 2 := by
      have h : (Fintype.card F).factorization q = 2 := hfactq
      rwa [Nat.card_eq_fintype_card]
    have hZqnat : Nat.card (centralizerIn P F) * q = Nat.card F := by
      have h : Fintype.card Z * q = Fintype.card F := hZq
      have h2 : Nat.card Z * q = Nat.card F := by
        simpa [Nat.card_eq_fintype_card] using h
      dsimp [Z] at h2
      exact h2
    have hext : IsCyclicPrimePowerExtremalAt q r G :=
      step4b_extremal_param hrprime hqprime hℓpred hcomp hcop hcardPr hcycF hZqnat
        hfactqnat hq2F
    have hcval : c = qConfigValue q r := by
      rw [qConfigValue]
      exact hcorner_eq_c.symm
    exact Or.inl ⟨r, hrprime, hℓpred, hcval, hext⟩
  · have hs0 : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    have hzb0 : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤
        1 / (psiC ℓ : ℚ) :=
      psiC_div_le_inv_psiC_of_prime_dvd_div hs0 hcardZdvd hℓprime hℓquot
    have hzb : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤
        (psiC ℓ : ℚ)⁻¹ := by
      simpa [one_div] using hzb0
    have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤
        (psiC ℓ : ℚ)⁻¹ := hzZ.trans hzb
    have hzmaxlt : (psiC ℓ : ℚ)⁻¹ < 1 := by
      have h := inv_psiC_prime_lt_one hℓprime
      simpa [one_div] using h
    have hcornerleZ :
        (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) +
            u r a ≤
          (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 :=
      linear_combination_le_corner huZ hu1 hzb hzmaxlt.le
    have hactuallecorner :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤
          (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 :=
      hactualleZ.trans hcornerleZ
    have hconfval : IsGeneralQConfigurationValue q (sgConfigValue ℓ r) :=
      Or.inr ⟨ℓ, r, hℓprime, hqℓlt, hrprime, hℓpred, rfl⟩
    have hcornermax0 : sgConfigValue ℓ r ≤ c := hc.2 _ hconfval
    have hcorner_sg :
        (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 = sgConfigValue ℓ r := by
      rw [sgConfigValue, div_eq_mul_inv]
    have hcornermax :
        (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 ≤ c := by
      rw [hcorner_sg]
      exact hcornermax0
    have hclecorner :
        c ≤ (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 := by
      rw [← hactual_eq_c]
      exact hactuallecorner
    have hcorner_eq_c :
        (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 = c :=
      le_antisymm hcornermax hclecorner
    have heqcorner :
        (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi Z : ℚ) / psiC (Fintype.card F)) +
          ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi F : ℚ) / psiC (Fintype.card F)) =
          (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 := by
      calc
        (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi Z : ℚ) / psiC (Fintype.card F)) +
          ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
            ((psi F : ℚ) / psiC (Fintype.card F)) = psiRatio G := hratio.symm
        _ = c := heq
        _ = (1 - u r 1) * (psiC ℓ : ℚ)⁻¹ + u r 1 :=
          hcorner_eq_c.symm
    obtain ⟨hueq, hzeq, hceq⟩ := linear_combination_eq_corner hu0 hu hz0 hz hcycbound
      (sg_u_prime_one_pos hrprime) (sg_u_prime_one_lt_one hrprime)
      hzmaxlt heqcorner
    have hueqra : u r a = u r 1 := by
      rw [u]
      rw [← hcardPpow]
      exact hueq
    have ha1 : a = 1 := eq_one_of_u_prime_pow_eq_u_prime_one hrprime ha hueqra
    subst a
    have hcardPr : Nat.card P = r := by
      rw [hcard, pow_one]
    have hpsiFeq : psi F = psiC (Fintype.card F) := by
      have hdenne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
      have h := hceq
      field_simp at h
      have hcast : (psi F : ℚ) = psiC (Fintype.card F) := by linarith
      exact_mod_cast hcast
    have hcycF : IsCyclic F := by
      apply isCyclic_of_psiC_le_psi
      exact hpsiFeq.symm.le
    have hzCeqinv : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) =
        (psiC ℓ : ℚ)⁻¹ :=
      le_antisymm hzb (hzeq ▸ hzZ)
    have hzCeq : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) =
        1 / (psiC ℓ : ℚ) := by
      simpa [one_div] using hzCeqinv
    obtain ⟨hfactell, hZell⟩ :=
      factorization_eq_one_and_mul_of_psiC_div_eq_inv_psiC hs0 hcardZdvd hℓprime
        hℓquot hzCeq
    have hfactellnat : (Nat.card F).factorization ℓ = 1 := by
      have h : (Fintype.card F).factorization ℓ = 1 := hfactell
      rwa [Nat.card_eq_fintype_card]
    have hZellnat : Nat.card (centralizerIn P F) * ℓ = Nat.card F := by
      have h : Fintype.card Z * ℓ = Fintype.card F := hZell
      have h2 : Nat.card Z * ℓ = Nat.card F := by
        simpa [Nat.card_eq_fintype_card] using h
      dsimp [Z] at h2
      exact h2
    have hext : IsPrimePrimeExtremalAt ℓ r G :=
      step4b_extremal_primePrime hrprime hℓprime hℓpred hcomp hcop hcardPr hcycF
        hZellnat hfactellnat
    have hcval : c = sgConfigValue ℓ r := by
      rw [← hcorner_sg]
      exact hcorner_eq_c.symm
    exact Or.inr ⟨ℓ, r, hℓprime, hqℓlt, hrprime, hℓpred, hcval, hext⟩

/-- Step 4a for the unified extremal type: a central coprime Sylow factor is
absorbed into the cyclic factor, whichever of the two configuration shapes the
complement has. -/
theorem step4a_eq_generalQ {q : ℕ} {c : ℚ} (hqprime : q.Prime)
    {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hFext : IsGeneralQExtremal q c F) :
    IsGeneralQExtremal q c G := by
  rcases hFext with hA | hB
  · obtain ⟨p, hp, hdiv, hcval, hFshape⟩ := hA
    have hlift : IsCyclicPrimePowerExtremalAt q p G :=
      step4a_eq_param hp hqprime hrprime ha hcard hcomp hcop hcentral hFshape
    exact Or.inl ⟨p, hp, hdiv, hcval, hlift⟩
  · obtain ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, hcval, hFshape⟩ := hB
    have hlift : IsPrimePrimeExtremalAt ℓ p G :=
      step4a_eq_primePrime hp hℓ hrprime ha hcard hcomp hcop hcentral hFshape
    exact Or.inr ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, hcval, hlift⟩

/-- Unified Step 4 equality analysis.  The centralising case inducts on the
complement; the noncentralising case is the maximal-configuration Step 4b
equality lemma. -/
theorem step4_eq_generalQ_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hc : IsConfigMax q c)
    {G : Type u} [Group G] [Fintype G]
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (heq : psiRatio G = c)
    (hrec : ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K < Fintype.card G →
      ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
      ¬ Group.IsNilpotent K → psiRatio K = c → IsGeneralQExtremal q c K) :
    IsGeneralQExtremal q c G := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, hq2F, hminF⟩ :=
    step4_setup_param (G := G) hqprime hqr hrprime hodd hqmin hq2 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F
  · have hFnil : ¬ Group.IsNilpotent F :=
      not_nilpotent_of_centralising_complement (G := G) hcomp hcentral hnonnil
    have hoddFf : ¬ 2 ∣ Fintype.card F := by
      intro h2
      have h2nat : 2 ∣ Nat.card F := by
        simpa [Nat.card_eq_fintype_card] using h2
      exact hoddF.not_two_dvd_nat h2nat
    have hq2Ff : q ^ 2 ∣ Fintype.card F := by
      simpa [Nat.card_eq_fintype_card] using hq2F
    have hminFf : (Fintype.card F).minFac = q := by
      simpa [Nat.card_eq_fintype_card] using hminF
    have hcardPpow : Fintype.card P = r ^ a := by
      have hnat : Nat.card P = r ^ a := hcard
      simpa [Nat.card_eq_fintype_card] using hnat
    have hcardPgt1 : 1 < Fintype.card P := by
      rw [hcardPpow]
      exact Nat.one_lt_pow ha.ne' hrprime.one_lt
    have hcardlt : Fintype.card F < Fintype.card G := by
      have hcardGft : Fintype.card G = Fintype.card P * Fintype.card F := by
        have h := hcardG
        repeat rw [Nat.card_eq_fintype_card] at h
        exact h
      rw [hcardGft]
      exact lt_mul_of_one_lt_left Fintype.card_pos hcardPgt1
    have hratioeq : psiRatio G = psiRatio F :=
      psiRatio_eq_of_centralising_complement (P := (P : Subgroup G)) (F := F)
        hrprime ha hcard hcomp hcop hcentral
    have heqF : psiRatio F = c := by
      rw [hratioeq] at heq
      exact heq
    have hFext : IsGeneralQExtremal q c F :=
      hrec hcardlt hoddFf hminFf hq2Ff hFnil heqF
    exact step4a_eq_generalQ hqprime hrprime ha hcard hcomp hcop hcentral hFext
  · push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn (P : Subgroup G) F := by
        rw [htop]
        trivial
      exact hf hfmem
    exact step4b_eq_generalQ_param hqprime hqodd hc hrprime hqr ha hcard hcomp hcop
      hoddF hq2F hminF hproper heq

/-- The cyclic prime-power extremal shape has the cyclic configuration value,
without bundling the arithmetic inputs into an equality-hypothesis structure. -/
theorem psiRatio_eq_qConfigValue_of_extremal {q p : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1)
    (G : Type u) [Group G] [Fintype G]
    (hext : IsCyclicPrimePowerExtremalAt q p G) :
    psiRatio G = qConfigValue q p := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hpsi : psi G = psi (E.group × cyclicZMod m) := psi_mulEquiv e
  have hcardG : Fintype.card G = Fintype.card (E.group × cyclicZMod m) :=
    Fintype.card_congr e.toEquiv
  have hcop_pq_m : (p * q).Coprime m := hmcop.symm
  have hcop_p_m : p.Coprime m :=
    hcop_pq_m.of_dvd_left (dvd_mul_right p q)
  have hcop_q_m : q.Coprime m :=
    hcop_pq_m.of_dvd_left (dvd_mul_left q p)
  have hcop_q2_m : (q ^ 2).Coprime m := hcop_q_m.pow_left 2
  have hcop_card_m : (p * q ^ 2).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_p_m, hcop_q2_m⟩
  have hcoptype : (Fintype.card E.group).Coprime (Fintype.card (cyclicZMod m)) := by
    rw [E.card_group]
    have hmcard : Fintype.card (cyclicZMod m) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod m
    rw [hmcard]
    exact hcop_card_m
  have hprod : psiRatio (E.group × cyclicZMod m) =
      (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1 := by
    rw [psiRatio_prod_of_coprime _ _ hcoptype,
      E.psiRatio_group_formula hp hq hdiv,
      psiRatio_of_cyclic, mul_one]
  have hratioG : psiRatio G = psiRatio (E.group × cyclicZMod m) := by
    dsimp [psiRatio]
    rw [hpsi, hcardG]
  exact hratioG.trans (hprod.trans rfl)

/-- The faithful prime-prime extremal shape has the prime-prime configuration
value, without bundling the arithmetic inputs into an equality-hypothesis
structure. -/
theorem psiRatio_eq_sgConfigValue_of_extremal {ℓ p : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hdiv : ℓ ∣ p - 1)
    (G : Type u) [Group G] [Fintype G]
    (hext : IsPrimePrimeExtremalAt ℓ p G) :
    psiRatio G = sgConfigValue ℓ p := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hpsi : psi G = psi (E.group × cyclicZMod m) := psi_mulEquiv e
  have hcardG : Fintype.card G = Fintype.card (E.group × cyclicZMod m) :=
    Fintype.card_congr e.toEquiv
  have hcop_lp_m : (ℓ * p).Coprime m := hmcop.symm
  have hcop_p_m : p.Coprime m :=
    hcop_lp_m.of_dvd_left (dvd_mul_left p ℓ)
  have hcop_ell_m : ℓ.Coprime m :=
    hcop_lp_m.of_dvd_left (dvd_mul_right ℓ p)
  have hcop_card_m : (p * ℓ).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_p_m, hcop_ell_m⟩
  have hcoptype : (Fintype.card E.group).Coprime (Fintype.card (cyclicZMod m)) := by
    rw [E.card_group]
    have hmcard : Fintype.card (cyclicZMod m) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod m
    rw [hmcard]
    exact hcop_card_m
  have hprod : psiRatio (E.group × cyclicZMod m) =
      (1 - u p 1) * ((1 : ℚ) / psiC ℓ) + u p 1 := by
    rw [psiRatio_prod_of_coprime _ _ hcoptype,
      E.psiRatio_group_formula hp hℓ hdiv,
      psiRatio_of_cyclic, mul_one]
  have hprodsg : psiRatio (E.group × cyclicZMod m) = sgConfigValue ℓ p := by
    rw [hprod, sgConfigValue, div_eq_mul_inv]
    ring
  have hratioG : psiRatio G = psiRatio (E.group × cyclicZMod m) := by
    dsimp [psiRatio]
    rw [hpsi, hcardG]
  exact hratioG.trans hprodsg

/-- Every unified extremal group attains its recorded configuration value. -/
theorem psiRatio_eq_of_isGeneralQExtremal {q : ℕ} {c : ℚ}
    (hq : q.Prime) (G : Type u) [Group G] [Fintype G]
    (hext : IsGeneralQExtremal q c G) :
    psiRatio G = c := by
  rcases hext with hA | hB
  · obtain ⟨p, hp, hdiv, hcval, hshape⟩ := hA
    have h := psiRatio_eq_qConfigValue_of_extremal hp hq hdiv G hshape
    rw [hcval]
    exact h
  · obtain ⟨ℓ, p, hℓ, _hqℓ, hp, hdiv, hcval, hshape⟩ := hB
    have h := psiRatio_eq_sgConfigValue_of_extremal hp hℓ hdiv G hshape
    rw [hcval]
    exact h

/-- Forward unified equality classification: every group in the `q²` scope
attaining a maximal configuration value has one of the two extremal shapes. -/
theorem equality_imp_isGeneralQExtremal {q : ℕ} {c : ℚ}
    (hc : IsConfigMax q c) (Hnum : Q2HypothesesV3 q c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsGeneralQExtremal q c G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n →
      ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = q → q ^ 2 ∣ Fintype.card H →
      ¬ Group.IsNilpotent H → psiRatio H = c → IsGeneralQExtremal q c H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard hoddH hqminH hq2H hnnH heqH
      have hge : c ≤ psiRatio H := le_of_eq heqH.symm
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H →
          ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
          ¬ Group.IsNilpotent K → psiRatio K = c →
          IsGeneralQExtremal q c K := by
        intro K hgrK hfinK hlt hoddK hqminK hq2K hnnK heqK
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl hoddK hqminK hq2K hnnK heqK
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
        (G := H) Hnum.q_prime hoddH hqminH hq2H hnnH hrdef
      have hqge5 : 5 ≤ q := Hnum.q_ge_five
      have hqne2 : q ≠ 2 := by omega
      have hrne2 : r ≠ 2 := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := Hnum.q_prime.odd_of_ne_two hqne2
      obtain ⟨tq, htq⟩ := hqodd
      have hrge5 : 5 ≤ r := by omega
      have hrdvdF : r ∣ Fintype.card H := by
        rw [← hrdef]
        exact Nat.maxPrimeFac_dvd
      have hrdvd : r ∣ Nat.card H := by
        simpa [Nat.card_eq_fintype_card] using hrdvdF
      have hoddNat : ¬ 2 ∣ Nat.card H := by
        intro h2
        exact hoddH (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_four_of_large_ratio_of_ge_param (G := H)
          Hnum.q_prime Hnum.c_pos hqminH hrdef
          (Hnum.step1 r hrprime hqr) hge
      have htri1 := step1_prime_trichotomy Hnum.q_prime Hnum.q_ge_five hrprime
        (G := H) hoddNat hqminH hrdvd x hxlt
      rcases htri1 with hidxeq | hnormal | hexceptional
      · obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_eq_generalQ_param Hnum.q_prime hqne2 hc (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
            P heqH hrec
        · exact absurd hnil hnnH
        · exact (false_of_primeIndexCase3_of_ge_with_dvd (G := H) Hnum.case3 hqminH
            hrprime hqr hrge5 P F hcase3 hge).elim
      · obtain ⟨P, hPnormal, hPcyclic⟩ := hnormal
        letI := hPnormal
        letI := hPcyclic
        exact step4_eq_generalQ_param Hnum.q_prime hqne2 hc (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
          P heqH hrec
      · obtain ⟨P, hPcyclic, hcount, hNC⟩ := hexceptional
        have hminmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card H → q ≤ ℓ ∧ ℓ ≤ r := by
          intro ℓ hℓprime hℓdvd
          constructor
          · have hminle : (Fintype.card H).minFac ≤ ℓ :=
              Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd
            rwa [hqminH] at hminle
          · have hcardne : Fintype.card H ≠ 0 := Fintype.card_ne_zero
            rw [← hrdef]
            exact Nat.le_maxPrimeFac hcardne hℓprime hℓdvd
        have hnonnormbound :=
          psiRatio_le_of_card_sylow_eq_two_mul_add_one (G := H)
            Hnum.q_prime hrprime hoddH hminmax hrdvdF P hNC hcount
        have hradd2 : q + 2 ≤ r :=
          add_two_le_of_odd_primes_lt Hnum.q_prime Hnum.q_ge_five hrprime hqr
        have hfirstle :=
          inv_sq_sub_add_one_le_of_ge_add_two (q := q) (r := r) hradd2
        have hboundle : 1 / ((r : ℚ) ^ 2 - r + 1) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 ≤
            1 / ((q : ℚ) ^ 2 + 3 * q + 3) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 :=
          add_le_add hfirstle le_rfl
        have hpsilt : psiRatio H < c :=
          lt_of_le_of_lt (hnonnormbound.trans hboundle) Hnum.nonnormal
        rw [heqH] at hpsilt
        exact ((lt_irrefl c) hpsilt).elim
  exact key (Fintype.card G) rfl hodd hqmin hq2 hnn heqG

/-- The unified equality classification at a maximal configuration value. -/
theorem generalQ_equality_iff {q : ℕ} {c : ℚ}
    (hq : q.Prime) (hc : IsConfigMax q c) (H : Q2HypothesesV3 q c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = c ↔ IsGeneralQExtremal q c G :=
  ⟨fun heq => equality_imp_isGeneralQExtremal hc H G hodd hqmin hq2 hnn heq,
    fun hext => psiRatio_eq_of_isGeneralQExtremal hq G hext⟩

end PsiQ2
