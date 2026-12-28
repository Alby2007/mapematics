import PsiQ2.General.NonNormalSylowGeneral
import PsiQ2.General.CubeObstruction
import PsiQ2.General.CubeDrop

/-!
# The non-normal cyclic Sylow estimate with the cube drop (GT Brief 14, M4)

The estimate of `NonNormalSylowGeneral` with the weighted drop as a parameter
`E`, followed by its instance `E = (q+1)/q⁴` supplied by the cube obstruction.
Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The ceiling supplied by the cube drop in the non-normal Sylow case. -/
def tauCube (q : ℕ) : ℚ :=
  (1 + ((q : ℚ) + 1) / (2 * (q : ℚ) ^ 3)) / ((q : ℚ) ^ 2 + 3 * q + 3) +
    ((q : ℚ) + 1) / (q : ℚ) ^ 4

/-- The non-normal cyclic-Sylow estimate with an arbitrary bound `E` for the
weighted drop at the centraliser index of a noncentral `r`-power element. -/
theorem psiRatio_le_of_nonnormal_cyclic_sylow_of_drop {r : ℕ} {E : ℚ}
    (hr : r.Prime) (hodd : ¬ 2 ∣ Fintype.card G) (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcountne : Nat.card (Sylow r G) ≠ 1) (hE : 0 ≤ E)
    (hdrop : ∀ y : G, (∃ i : ℕ, orderOf y = r ^ i) → y ∉ Subgroup.center G →
      ((centralizerIn (Subgroup.zpowers y)
          ((MonoidHom.transferSylow P hNC).ker)).index : ℚ) *
        (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) /
          (centralizerIn (Subgroup.zpowers y)
            ((MonoidHom.transferSylow P hNC).ker)).index) : ℚ) /
          (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker)) : ℚ) ≤ E) :
    psiRatio G ≤
      (psiC (r ^ ((Nat.card G).factorization r - 1)) : ℚ) /
          (psiC (r ^ ((Nat.card G).factorization r)) : ℚ) *
        (1 + (Nat.card (Sylow r G) : ℚ) / (2 * r + 1) * E) + E := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  let n : ℕ := Nat.card (Sylow r G)
  let a : ℕ := (Nat.card G).factorization r
  let s : ℕ := Nat.card M
  let REl := PrimePowerElement r G
  let C (y : REl) : Subgroup M := centralizerIn (Subgroup.zpowers (y : G)) M
  let f (y : REl) : ℚ := (orderOf (y : G) : ℚ) * (psi (C y) : ℚ)
  let central (y : REl) : Prop := (y : G) ∈ Subgroup.center G
  let isgen (y : REl) : Prop := orderOf (y : G) = r ^ a
  have hspos_nat : 0 < s := by
    dsimp [s]
    exact Finite.card_pos
  have hs0 : s ≠ 0 := hspos_nat.ne'
  have hMnot : ¬ r ∣ s := by
    simpa [s, M] using MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hsG : s ∣ Fintype.card G := by
    have h : Nat.card M ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
    exact h
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hodd hrdvd
  have ha_pos : 0 < a := by
    dsimp [a]
    have hrdvdNat : r ∣ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using hrdvd
    exact Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hrdvdNat
  have hYpos : (0 : ℚ) < psiC s := by exact_mod_cast psiC_pos hs0
  have hXpos : (0 : ℚ) < psiC (r ^ a) := by
    exact_mod_cast psiC_pos (pow_pos hr.pos a).ne'
  have hbasepos : (0 : ℚ) < 2 * r + 1 := by positivity
  -- the bound at a noncentral `r`-power element
  have hlowC : ∀ y : G, (∃ i : ℕ, orderOf y = r ^ i) → y ∉ Subgroup.center G →
      (psi (centralizerIn (Subgroup.zpowers y) M) : ℚ) ≤
        E * (psiC s : ℚ) / (2 * r + 1) := by
    intro y hy hyNC
    let K : Subgroup M := centralizerIn (Subgroup.zpowers y) M
    let t : ℕ := K.index
    have hmod : t ≡ 1 [MOD r] := centralizerIn_zpowers_index_modEq_one (G := G) hr P hNC hy
    have htpos : 0 < t := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have htne1 : t ≠ 1 := fun h1 =>
      centralizerIn_zpowers_ne_top_of_not_mem_center (G := G) hr P hNC hy hyNC
        (Subgroup.index_eq_one.mp h1)
    have ht1 : 1 < t := by omega
    have htdvd : t ∣ s := Subgroup.index_dvd_card K
    have htodd : ¬ 2 ∣ t := fun h2 => hodd ((h2.trans htdvd).trans hsG)
    have htge : 2 * r + 1 ≤ t :=
      two_mul_add_one_le_of_modEq_one_odd hr hr2 hmod ht1 htodd
    have hcardrel : Nat.card K * t = s := K.card_mul_index
    have hcardK : Nat.card K = s / t := Nat.eq_div_of_mul_eq_left htpos.ne' hcardrel
    have hpsi : psi K ≤ psiC (s / t) := by
      have h0 : psi K ≤ psiC (Nat.card K) := by
        have h := aaiStatement_proved (H := K)
        rwa [← Nat.card_eq_fintype_card] at h
      rwa [hcardK] at h0
    have hw : (t : ℚ) * (psiC (s / t) : ℚ) ≤ E * psiC s :=
      (div_le_iff₀ hYpos).mp (hdrop y hy hyNC)
    have htQ : (0 : ℚ) < t := by exact_mod_cast htpos
    have hstep : (psiC (s / t) : ℚ) ≤ E * psiC s / t := by
      rw [le_div_iff₀ htQ, mul_comm]
      exact hw
    have hden : (2 * r + 1 : ℚ) ≤ t := by exact_mod_cast htge
    have hpsiQ : (psi K : ℚ) ≤ psiC (s / t) := by exact_mod_cast hpsi
    exact hpsiQ.trans (hstep.trans
      (div_le_div_of_nonneg_left (mul_nonneg hE hYpos.le) hbasepos hden))
  -- the three classes of `r`-power elements
  let FC : Finset REl := (Finset.univ : Finset REl).filter central
  let FNC : Finset REl := (Finset.univ : Finset REl).filter (fun y => ¬ central y)
  let FG : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => ¬ central y ∧ isgen y)
  let FL : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => ¬ central y ∧ ¬ isgen y)
  have hover : (psi G : ℚ) ≤ ∑ y : REl, f y := by
    have h := psi_le_sum_primePower_centralizer (G := G) hr P hNC
    dsimp [f, C, M, REl]
    exact_mod_cast h
  have hC : (∑ y ∈ FC, f y) ≤ (psi Zr : ℚ) * psi M := by
    have h := sum_central_primePower_weighted_le (G := G) hr P hNC
    dsimp [FC, f, C, M, Zr, central, REl]
    exact_mod_cast h
  have hG : (∑ y ∈ FG, f y) ≤ (n : ℚ) * psiC (r ^ a) * psiC (s / n) := by
    have h := sum_generator_primePower_weighted_le (G := G) hr P hNC
    dsimp [FG, f, C, M, central, isgen, REl, n, a, s]
    exact_mod_cast h
  have hL : (∑ y ∈ FL, f y) ≤
      (n : ℚ) * psiC (r ^ (a - 1)) * (E * (psiC s : ℚ) / (2 * r + 1)) := by
    let B : ℚ := E * (psiC s : ℚ) / (2 * r + 1)
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hE hYpos.le) hbasepos.le
    have hterm : ∀ y ∈ FL, f y ≤ (orderOf (y : G) : ℚ) * B := by
      intro y hy
      exact mul_le_mul_of_nonneg_left
        (hlowC (y : G) y.2 (Finset.mem_filter.mp hy).2.1) (by positivity)
    let FO : Finset REl := (Finset.univ : Finset REl).filter
      (fun y => orderOf (((y : PrimePowerElement r G) : G)) ≤ r ^ (a - 1))
    have hsubset : FL ⊆ FO := by
      intro y hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ y, ?_⟩
      have hyne : orderOf (y : G) ≠ r ^ a := (Finset.mem_filter.mp hy).2.2
      obtain ⟨Q, hQle⟩ := (isPGroup_zpowers_of_primePower (G := G) y.2).exists_le_sylow
      have hymem : (y : G) ∈ (Q : Subgroup G) := hQle (Subgroup.mem_zpowers _)
      have hdvd0 : orderOf (⟨(y : G), hymem⟩ : Q) ∣ Nat.card (Q : Subgroup G) :=
        orderOf_dvd_natCard _
      have hcoe : orderOf (⟨(y : G), hymem⟩ : Q) = orderOf (y : G) :=
        (Subgroup.orderOf_coe (⟨(y : G), hymem⟩ : Q)).symm
      have hcardQ : Nat.card (Q : Subgroup G) = r ^ a := Sylow.card_eq_multiplicity Q
      have hdvd : orderOf (y : G) ∣ r ^ a := by
        rwa [hcoe, hcardQ] at hdvd0
      exact orderOf_le_pred_pow_of_prime_power_ne_top (G := G) hr y.2 hdvd hyne ha_pos
    have hnat : (∑ y ∈ FL, orderOf (y : G)) ≤ n * psiC (r ^ (a - 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun x _ _ => Nat.zero_le _).trans
        (sum_orderOf_primePower_filter_le_cardSylow_mul_psiC (G := G)
          hr P hPcyclic rfl (Nat.sub_le a 1))
    have hQ : (∑ y ∈ FL, (orderOf (y : G) : ℚ)) ≤ (n : ℚ) * psiC (r ^ (a - 1)) := by
      exact_mod_cast hnat
    calc (∑ y ∈ FL, f y) ≤ ∑ y ∈ FL, (orderOf (y : G) : ℚ) * B := Finset.sum_le_sum hterm
      _ = (∑ y ∈ FL, (orderOf (y : G) : ℚ)) * B := by rw [Finset.sum_mul]
      _ ≤ ((n : ℚ) * psiC (r ^ (a - 1))) * B := mul_le_mul_of_nonneg_right hQ hB
  have hFGeq : FNC.filter isgen = FG := by
    ext y
    simp [FNC, FG]
  have hFLeq : FNC.filter (fun y => ¬ isgen y) = FL := by
    ext y
    simp [FNC, FL]
  have hsplitC : (∑ y ∈ FC, f y) + (∑ y ∈ FNC, f y) = ∑ y : REl, f y :=
    Finset.sum_filter_add_sum_filter_not Finset.univ central f
  have hsplitNC : (∑ y ∈ FG, f y) + (∑ y ∈ FL, f y) = ∑ y ∈ FNC, f y := by
    rw [← hFGeq, ← hFLeq]
    exact Finset.sum_filter_add_sum_filter_not FNC isgen f
  have hnum : (psi G : ℚ) ≤
      (psi Zr : ℚ) * psi M + (n : ℚ) * psiC (r ^ a) * psiC (s / n) +
        (n : ℚ) * psiC (r ^ (a - 1)) * (E * (psiC s : ℚ) / (2 * r + 1)) := by
    refine hover.trans ?_
    rw [← hsplitC, ← hsplitNC, ← add_assoc]
    exact add_le_add (add_le_add hC hG) hL
  -- the denominator factorises
  have hcardP : Nat.card (P : Subgroup G) = r ^ a := Sylow.card_eq_multiplicity P
  have hcardNat : s * r ^ a = Nat.card G := by
    have hmul := (MonoidHom.ker_transferSylow_isComplement' P hNC).card_mul_card
    rwa [hcardP] at hmul
  have hcardFintype : Fintype.card G = s * r ^ a :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans hcardNat.symm
  have hcop : s.Coprime (r ^ a) :=
    (hr.coprime_iff_not_dvd.mpr hMnot).symm.pow_right a
  have hden : psiC (Fintype.card G) = psiC s * psiC (r ^ a) := by
    rw [hcardFintype]
    exact psiC_mul_coprime hcop
  -- the generator term is the drop at a generator of `P`
  have hgen : (n : ℚ) * (psiC (s / n) : ℚ) / psiC s ≤ E := by
    haveI := hPcyclic
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
    have hordg : orderOf g = r ^ a := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg]
      exact hcardP
    have hord : orderOf (g : G) = r ^ a := by
      rw [Subgroup.orderOf_coe]
      exact hordg
    have hidx : (centralizerIn (Subgroup.zpowers (g : G)) M).index = n :=
      centralizerIn_zpowers_index_eq_cardSylow_of_order_eq_factorization
        (G := G) hr P hNC ⟨a, hord⟩ hord
    have hgNC : (g : G) ∉ Subgroup.center G := by
      intro hc
      have htop : centralizerIn (Subgroup.zpowers (g : G)) M = ⊤ := by
        apply top_le_iff.mp
        intro m _
        rw [mem_centralizerIn]
        intro x
        have hx : (x : G) ∈ Subgroup.center G := Subgroup.zpowers_le.mpr hc x.2
        exact ((Subgroup.mem_center_iff.mp hx) ((m : M) : G)).symm
      rw [htop, Subgroup.index_top] at hidx
      exact hcountne hidx.symm
    have h : ((centralizerIn (Subgroup.zpowers (g : G)) M).index : ℚ) *
        (psiC (s / (centralizerIn (Subgroup.zpowers (g : G)) M).index) : ℚ) /
          psiC s ≤ E := hdrop (g : G) ⟨a, hord⟩ hgNC
    rwa [hidx] at h
  -- the central term
  have hcentral : ((psi Zr : ℚ) / psiC (r ^ a)) * ((psi M : ℚ) / psiC s) ≤
      (psiC (r ^ (a - 1)) : ℚ) / psiC (r ^ a) := by
    have hBle1 : (psi M : ℚ) / psiC s ≤ 1 := by
      have h : psi M ≤ psiC s := by
        have h0 := aaiStatement_proved (H := M)
        rwa [← Nat.card_eq_fintype_card] at h0
      exact div_le_one_of_le₀ (by exact_mod_cast h) hYpos.le
    obtain ⟨e, helt, hcardZ⟩ :=
      exists_card_center_inf_sylow_pow_lt_of_card_sylow_ne_one (G := G) hr P hcountne
    have hZ : psi Zr ≤ psiC (r ^ (a - 1)) := by
      have h0 : psi Zr ≤ psiC (Nat.card Zr) := by
        have h := aaiStatement_proved (H := Zr)
        rwa [← Nat.card_eq_fintype_card] at h
      have hcardZ' : Nat.card Zr = r ^ e := hcardZ
      rw [hcardZ'] at h0
      exact h0.trans (psiC_prime_pow_mono hr (Nat.le_pred_of_lt helt))
    calc ((psi Zr : ℚ) / psiC (r ^ a)) * ((psi M : ℚ) / psiC s)
        ≤ ((psi Zr : ℚ) / psiC (r ^ a)) * 1 :=
          mul_le_mul_of_nonneg_left hBle1 (by positivity)
      _ = (psi Zr : ℚ) / psiC (r ^ a) := mul_one _
      _ ≤ (psiC (r ^ (a - 1)) : ℚ) / psiC (r ^ a) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hZ) hXpos.le
  have hmaindiv : psiRatio G ≤
      ((psi Zr : ℚ) * psi M + (n : ℚ) * psiC (r ^ a) * psiC (s / n) +
        (n : ℚ) * psiC (r ^ (a - 1)) * (E * (psiC s : ℚ) / (2 * r + 1))) /
          ((psiC s : ℚ) * psiC (r ^ a)) := by
    rw [psiRatio, hden, Nat.cast_mul]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have halg : ∀ {A B X Y Z W e nn base : ℚ}, X ≠ 0 → Y ≠ 0 → base ≠ 0 →
      (A * B + nn * X * Z + nn * W * (e * Y / base)) / (Y * X) =
        (A / X) * (B / Y) + nn * Z / Y + (W / X) * (1 * (nn / base * e)) := by
    intro A B X Y Z W e nn base hX hY hbase
    field_simp [hX, hY, hbase]
  rw [halg hXpos.ne' hYpos.ne' hbasepos.ne'] at hmaindiv
  change psiRatio G ≤ (psiC (r ^ (a - 1)) : ℚ) / psiC (r ^ a) *
      (1 + (n : ℚ) / (2 * r + 1) * E) + E
  refine hmaindiv.trans ?_
  rw [one_mul, mul_add, mul_one]
  have h := add_le_add (add_le_add hcentral hgen)
    (le_refl ((psiC (r ^ (a - 1)) : ℚ) / psiC (r ^ a) * ((n : ℚ) / (2 * r + 1) * E)))
  linarith

/-- The uniform consequence when `r ≥ q+2` and `n_r < qr`, for any drop bound
`E`. -/
theorem psiRatio_le_uniform_of_drop {q r : ℕ} {E : ℚ}
    (hq : q.Prime) (hr : r.Prime) (hodd : ¬ 2 ∣ Fintype.card G)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcountne : Nat.card (Sylow r G) ≠ 1)
    (hcountlt : (Nat.card (Sylow r G) : ℚ) < q * r)
    (hrge : q + 2 ≤ r) (hE : 0 ≤ E)
    (hdrop : ∀ y : G, (∃ i : ℕ, orderOf y = r ^ i) → y ∉ Subgroup.center G →
      ((centralizerIn (Subgroup.zpowers y)
          ((MonoidHom.transferSylow P hNC).ker)).index : ℚ) *
        (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) /
          (centralizerIn (Subgroup.zpowers y)
            ((MonoidHom.transferSylow P hNC).ker)).index) : ℚ) /
          (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker)) : ℚ) ≤ E) :
    psiRatio G ≤
      (1 + (q : ℚ) / 2 * E) / ((q : ℚ) ^ 2 + 3 * q + 3) + E := by
  have hrefined := psiRatio_le_of_nonnormal_cyclic_sylow_of_drop (G := G)
    hr hodd hrdvd P hPcyclic hNC hcountne hE hdrop
  set n : ℕ := Nat.card (Sylow r G)
  set a : ℕ := (Nat.card G).factorization r with ha
  set R : ℚ := (psiC (r ^ (a - 1)) : ℚ) / (psiC (r ^ a) : ℚ) with hR
  have ha_pos : 0 < a := by
    have hrdvdNat : r ∣ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using hrdvd
    exact Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hrdvdNat
  have hquot : r ∣ r ^ a / r ^ (a - 1) := by
    rw [Nat.pow_div (Nat.sub_le a 1) hr.pos]
    have hexp : a - (a - 1) = 1 := by omega
    rw [hexp, pow_one]
  have hRleInv : R ≤ 1 / ((r : ℚ) ^ 2 - r + 1) :=
    psiC_div_le_inv_quad_of_prime_dvd_div (pow_ne_zero a hr.ne_zero)
      (Nat.pow_dvd_pow r (Nat.sub_le a 1)) hr hquot
  have hrgeQ : ((q : ℚ) + 2) ≤ r := by exact_mod_cast hrge
  have hfactor : 0 ≤ ((r : ℚ) - (q + 2)) * ((r : ℚ) + q + 1) :=
    mul_nonneg (sub_nonneg.mpr hrgeQ) (by positivity)
  have hdenle : (q : ℚ) ^ 2 + 3 * q + 3 ≤ (r : ℚ) ^ 2 - r + 1 := by nlinarith
  have hdenqpos : (0 : ℚ) < (q : ℚ) ^ 2 + 3 * q + 3 := by positivity
  have hRle : R ≤ 1 / ((q : ℚ) ^ 2 + 3 * q + 3) :=
    hRleInv.trans (one_div_le_one_div_of_le hdenqpos hdenle)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hbasepos : (0 : ℚ) < 2 * r + 1 := by positivity
  have hdivlt : (n : ℚ) / (2 * r + 1) < (q : ℚ) / 2 := by
    rw [div_lt_iff₀ hbasepos]
    nlinarith
  have hXle : (n : ℚ) / (2 * r + 1) * E ≤ (q : ℚ) / 2 * E :=
    mul_le_mul_of_nonneg_right hdivlt.le hE
  have hRnonneg : 0 ≤ R := by positivity
  have hF : 0 ≤ 1 + (q : ℚ) / 2 * E := by
    have : 0 ≤ (q : ℚ) / 2 * E := mul_nonneg (by positivity) hE
    linarith
  have h1 : R * (1 + (n : ℚ) / (2 * r + 1) * E) ≤ R * (1 + (q : ℚ) / 2 * E) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hXle 1) hRnonneg
  have h2 : R * (1 + (q : ℚ) / 2 * E) ≤
      (1 / ((q : ℚ) ^ 2 + 3 * q + 3)) * (1 + (q : ℚ) / 2 * E) :=
    mul_le_mul_of_nonneg_right hRle hF
  rw [one_div_mul_eq_div] at h2
  linarith

/-- **M4.**  The non-normal cyclic-Sylow case with `r ≥ q+2` and `n_r < qr`
is bounded by `tauCube q`. -/
theorem psiRatio_le_tauCube {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcountne : Nat.card (Sylow r G) ≠ 1)
    (hcountlt : (Nat.card (Sylow r G) : ℚ) < q * r)
    (hrge : q + 2 ≤ r) :
    psiRatio G ≤ tauCube q := by
  have hE : (0 : ℚ) ≤ ((q : ℚ) + 1) / (q : ℚ) ^ 4 := by positivity
  have h := psiRatio_le_uniform_of_drop (G := G) (E := ((q : ℚ) + 1) / (q : ℚ) ^ 4)
    hq hr hodd hrdvd P hPcyclic hNC hcountne hcountlt hrge hE (by
      intro y hy hyNC
      set M : Subgroup G := (MonoidHom.transferSylow P hNC).ker with hM
      set t : ℕ := (centralizerIn (Subgroup.zpowers y) M).index with ht
      have hMG : Nat.card M ∣ Fintype.card G := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
      have htpos : 0 < t := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have htne1 : t ≠ 1 := fun h1 =>
        centralizerIn_zpowers_ne_top_of_not_mem_center (G := G) hr P hNC hy hyNC
          (Subgroup.index_eq_one.mp h1)
      refine weighted_psiC_ratio_le_cube hq (Nat.card_pos (α := M)).ne'
        (Subgroup.index_dvd_card _) (by omega) (fun ℓ hℓ hℓt => ?_)
        (fun ℓ hℓ hℓs => (hmin ℓ hℓ (hℓs.trans hMG)).1)
      exact three_le_factorization_centralizerIn_zpowers_index (G := G) hr hℓ hodd
        (fun p hp hpG => (hmin p hp hpG).2) P hNC hy hℓt)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have heq : (q : ℚ) / 2 * (((q : ℚ) + 1) / (q : ℚ) ^ 4) =
      ((q : ℚ) + 1) / (2 * (q : ℚ) ^ 3) := by
    field_simp
  rw [heq] at h
  exact h

end PsiQ2
