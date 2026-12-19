import PsiQ2.Parametric.Classification
import PsiQ2.General.SylowIndexFour

/-!
# Parametric equality classification with the index-`4r` Step 1′

This module is the v3 equality layer.  Its Step 4 equality arguments are the
same numerical arguments as in the v2 layer; the difference is only the
trichotomy feeding them, which now also treats the exceptional non-normal
Sylow configuration.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- Numerical equality input for the v3 framework.  Apart from the stronger
base bundle, the fields are the same cyclic-prime-power equality inputs as in
`Q2EqualityHypothesesV2`. -/
structure Q2EqualityHypothesesV3 (q p : ℕ) (c : ℚ) : Prop where
  base : Q2HypothesesV3 q c
  p_prime : p.Prime
  q_dvd_p_sub_one : q ∣ p - 1
  c_eq_config : c =
    (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1
  u_max_pos : 0 < u p 1
  u_max_lt_one : u p 1 < 1
  z_max_lt_one : (psiC q : ℚ) / psiC (q ^ 2) < 1
  u_upper_at_q : ∀ (r a : ℕ), r.Prime → q < r → q ∣ r - 1 → 0 < a →
    u r a ≤ u p 1
  u_upper_eq_at_q : ∀ (r a : ℕ), r.Prime → q < r → q ∣ r - 1 → 0 < a →
    u r a = u p 1 → r = p ∧ a = 1
  z_upper : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    (psiC d : ℚ) / psiC s ≤ (psiC q : ℚ) / psiC (q ^ 2)
  z_upper_eq : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    (psiC d : ℚ) / psiC s = (psiC q : ℚ) / psiC (q ^ 2) →
    s.factorization q = 2 ∧ d * q = s
  step4b_offq_strict : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 → ℓ ≠ q →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a < c

/-- **Parametric Step 4b equality chain.**  In the noncentralising
configuration, equality to the configuration constant forces the extremal
structure. -/
theorem step4b_eq_param_v3 {q p : ℕ} {c : ℚ} (HE : Q2EqualityHypothesesV3 q p c)
    {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hproper : centralizerIn P F ≠ ⊤)
    (heq : psiRatio G = c) :
    IsCyclicPrimePowerExtremalAt q p G := by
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
  have hzb : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤
      (psiC q : ℚ) / psiC (q ^ 2) :=
    HE.z_upper (Fintype.card F) (Fintype.card Z) hsodd hminFft hq2s hcardZdvd hcardZne
  have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC q : ℚ) / psiC (q ^ 2) := hzZ.trans hzb
  have hucard : (Fintype.card P : ℚ) / psiC (Fintype.card P) = u r a := by
    rw [u, ← hcardPpow]
  have hℓeq : ℓ = q := by
    by_contra hne
    have hstrictC := HE.step4b_offq_strict r a (Fintype.card F) (Fintype.card Z) ℓ
      hrprime hqr ha hsodd hminFft hq2s hcardZdvd hcardZne
      hℓprime hqleℓ hℓquot hℓpred hne
    have hu1 : u r a ≤ 1 := u_le_one hrprime ha
    have hcoefnonneg : 0 ≤ 1 - u r a := sub_nonneg.mpr hu1
    have hzpart : (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) ≤
        (1 - u r a) * ((psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F)) := by
      have hzZ' : (psi Z : ℚ) / psiC (Fintype.card F) ≤
          (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := hzZ
      exact mul_le_mul_of_nonneg_left hzZ' hcoefnonneg
    have hvpart : u r a * ((psi F : ℚ) / psiC (Fintype.card F)) ≤ u r a * 1 := by
      exact mul_le_mul_of_nonneg_left hcycbound (u_nonneg r a)
    have hactualle :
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
    have hstrictActual :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) < c :=
      lt_of_le_of_lt hactualle hstrictC
    have heqActual :
        (1 - u r a) * ((psi Z : ℚ) / psiC (Fintype.card F)) +
            u r a * ((psi F : ℚ) / psiC (Fintype.card F)) = c := by
      rw [← hucard, ← hratio, heq]
    linarith
  subst ℓ
  have hu : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ u p 1 := by
    have hub := HE.u_upper_at_q r a hrprime hqr hℓpred ha
    rw [u] at hub
    rwa [← hcardPpow] at hub
  -- the equality forcing
  have heqcorner :
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) =
        (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1 := by
    rw [← hratio, heq]
    exact HE.c_eq_config
  obtain ⟨hueq, hzeq, hceq⟩ := linear_combination_eq_corner hu0 hu hz0 hz hcycbound
    HE.u_max_pos HE.u_max_lt_one HE.z_max_lt_one heqcorner
  -- `u` equality forces `r = p` and `a = 1`
  have hueqra : u r a = u p 1 := by
    rw [u]
    rw [← hcardPpow]
    exact hueq
  obtain ⟨hrp, ha1⟩ := HE.u_upper_eq_at_q r a hrprime hqr hℓpred ha hueqra
  subst r
  subst a
  have hcardPp : Nat.card P = p := by
    rw [hcard, pow_one]
  -- `c = 1` forces `F` cyclic
  have hpsiFeq : psi F = psiC (Fintype.card F) := by
    have hdenne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
    have h := hceq
    field_simp at h
    have hcast : (psi F : ℚ) = psiC (Fintype.card F) := by linarith
    exact_mod_cast hcast
  have hcycF : IsCyclic F := by
    apply isCyclic_of_psiC_le_psi
    exact hpsiFeq.symm.le
  -- `z` equality sandwich
  have hzCeq : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) =
      (psiC q : ℚ) / psiC (q ^ 2) :=
    le_antisymm hzb (hzeq ▸ hzZ)
  obtain ⟨hfactq, hZq⟩ := HE.z_upper_eq (Fintype.card F) (Fintype.card Z)
    hsodd hminFft hq2s hcardZdvd hcardZne hzCeq
  -- transport to `Nat.card` statements and apply the extremal assembly
  have hfactqnat : (Nat.card F).factorization q = 2 := by
    have h : (Fintype.card F).factorization q = 2 := hfactq
    rwa [Nat.card_eq_fintype_card]
  have hZqnat : Nat.card (centralizerIn P F) * q = Nat.card F := by
    have h : Fintype.card Z * q = Fintype.card F := hZq
    have h2 : Nat.card Z * q = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using h
    dsimp [Z] at h2
    exact h2
  exact step4b_extremal_param HE.p_prime HE.base.q_prime HE.q_dvd_p_sub_one
    hcomp hcop hcardPp hcycF hZqnat hfactqnat hq2F





/-- The shared parametric Step 4 branch in the equality case: a cyclic normal
Sylow `r`-subgroup, its complement, and the centralising/noncentralising
dichotomy, producing the extremal structure. -/
theorem step4_eq_param_v3 {q p : ℕ} {c : ℚ} (HE : Q2EqualityHypothesesV3 q p c)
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
      ¬ Group.IsNilpotent K → psiRatio K = c → IsCyclicPrimePowerExtremalAt q p K) :
    IsCyclicPrimePowerExtremalAt q p G := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, hq2F, hminF⟩ :=
    step4_setup_param (G := G) HE.base.q_prime hqr hrprime hodd hqmin hq2 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F
  · -- Step 4a: the complement centralises `P`; use the recursion on `F`
    have hFnil : ¬ Group.IsNilpotent F :=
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
    have hFext : IsCyclicPrimePowerExtremalAt q p F :=
      hrec hcardlt hoddFf hminFf hq2Ff hFnil heqF
    exact step4a_eq_param HE.p_prime HE.base.q_prime hrprime ha hcard hcomp hcop hcentral hFext
  · -- Step 4b: the noncentralising case
    push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn (P : Subgroup G) F := by
        rw [htop]
        trivial
      exact hf hfmem
    exact step4b_eq_param_v3 HE hrprime hqr ha hcard hcomp hcop hoddF hq2F hminF hproper heq





/-- The backward direction: groups of the parametric extremal shape attain the
configuration constant. -/
theorem psiRatio_eq_of_isCyclicPrimePowerExtremalAt_v3 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypothesesV3 q p c)
    (G : Type u) [Group G] [Fintype G]
    (hext : IsCyclicPrimePowerExtremalAt q p G) :
    psiRatio G = c := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  haveI : NeZero p := ⟨HE.p_prime.ne_zero⟩
  haveI : NeZero q := ⟨HE.base.q_prime.ne_zero⟩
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
      E.psiRatio_group_formula HE.p_prime HE.base.q_prime HE.q_dvd_p_sub_one,
      psiRatio_of_cyclic, mul_one]
  have hratioG : psiRatio G = psiRatio (E.group × cyclicZMod m) := by
    dsimp [psiRatio]
    rw [hpsi, hcardG]
  exact hratioG.trans (hprod.trans HE.c_eq_config.symm)




/-- Forward v3 equality classification.  The proof is the v2 induction with
Step 1 replaced by the index-`4r` trichotomy; the additional non-normal Sylow
case is strictly below the target constant by the `nonnormal` numerical
input. -/
theorem equality_imp_isCyclicPrimePowerExtremalAt_v3 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypothesesV3 q p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsCyclicPrimePowerExtremalAt q p G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n →
      ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = q → q ^ 2 ∣ Fintype.card H →
      ¬ Group.IsNilpotent H → psiRatio H = c → IsCyclicPrimePowerExtremalAt q p H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard hoddH hqminH hq2H hnnH heqH
      have hge : c ≤ psiRatio H := le_of_eq heqH.symm
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H →
          ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
          ¬ Group.IsNilpotent K → psiRatio K = c →
          IsCyclicPrimePowerExtremalAt q p K := by
        intro K hgrK hfinK hlt hoddK hqminK hq2K hnnK heqK
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl hoddK hqminK hq2K hnnK heqK
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
        (G := H) HE.base.q_prime hoddH hqminH hq2H hnnH hrdef
      have hqge5 : 5 ≤ q := HE.base.q_ge_five
      have hqne2 : q ≠ 2 := by omega
      have hrne2 : r ≠ 2 := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := HE.base.q_prime.odd_of_ne_two hqne2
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
          HE.base.q_prime HE.base.c_pos hqminH hrdef
          (HE.base.step1 r hrprime hqr) hge
      have htri1 := step1_prime_trichotomy HE.base.q_prime HE.base.q_ge_five hrprime
        (G := H) hoddNat hqminH hrdvd x hxlt
      rcases htri1 with hidxeq | hnormal | hexceptional
      · obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_eq_param_v3 HE (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
            P heqH hrec
        · exact absurd hnil hnnH
        · exact (false_of_primeIndexCase3_of_ge_with_dvd (G := H) HE.base.case3 hqminH
            hrprime hqr hrge5 P F hcase3 hge).elim
      · obtain ⟨P, hPnormal, hPcyclic⟩ := hnormal
        letI := hPnormal
        letI := hPcyclic
        exact step4_eq_param_v3 HE (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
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
            HE.base.q_prime hrprime hoddH hminmax hrdvdF P hNC hcount
        have hradd2 : q + 2 ≤ r :=
          add_two_le_of_odd_primes_lt HE.base.q_prime HE.base.q_ge_five hrprime hqr
        have hfirstle :=
          inv_sq_sub_add_one_le_of_ge_add_two (q := q) (r := r) hradd2
        have hboundle : 1 / ((r : ℚ) ^ 2 - r + 1) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 ≤
            1 / ((q : ℚ) ^ 2 + 3 * q + 3) + ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 :=
          add_le_add hfirstle le_rfl
        have hpsilt : psiRatio H < c :=
          lt_of_le_of_lt (hnonnormbound.trans hboundle) HE.base.nonnormal
        rw [heqH] at hpsilt
        exact ((lt_irrefl c) hpsilt).elim
  exact key (Fintype.card G) rfl hodd hqmin hq2 hnn heqG

/-- The v3 parametric equality characterisation at a fixed extremal prime. -/
theorem cyclicPrimePower_equality_iff_at_v3 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypothesesV3 q p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = c ↔ IsCyclicPrimePowerExtremalAt q p G :=
  ⟨fun heq => equality_imp_isCyclicPrimePowerExtremalAt_v3 HE G hodd hqmin hq2 hnn heq,
    psiRatio_eq_of_isCyclicPrimePowerExtremalAt_v3 HE G⟩

end PsiQ2
