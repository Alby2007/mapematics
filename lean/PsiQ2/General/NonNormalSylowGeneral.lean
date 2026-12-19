import PsiQ2.General.NonNormalSylow
import PsiQ2.General.CyclicPrimeDrop
import PsiQ2.General.PrimeIndex

/-!
# Refined non-normal cyclic Sylow estimate

This file sharpens the Burnside-complement estimate in the non-normal cyclic
Sylow case by separating elements which generate a Sylow subgroup from the
lower-order elements.  The resulting arithmetic ceiling is `tau q`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The arithmetic ceiling supplied by the refined non-normal-Sylow estimate. -/
def tau (q : ℕ) : ℚ :=
  (1 + ((q : ℚ) + 1) ^ 2 / (2 * (q : ℚ) ^ 3)) /
      ((q : ℚ) ^ 2 + 3 * q + 3) +
    ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4

/-- Prime-power-order elements whose order is at most a prescribed power. -/
abbrev LowPrimePowerElement (r b : ℕ) (G : Type*) [Group G] :=
  {y : G // (∃ i : ℕ, orderOf y = r ^ i) ∧ orderOf y ≤ r ^ b}

/-- In a cyclic group of order `r^a`, the sum of the orders of elements of
order at most `r^b` is bounded by the cyclic value at `r^b`. -/
theorem sum_orderOf_low_power_le_psiC_pow {r a b : ℕ} (hr : r.Prime)
    {H : Type u} [Group H] [Fintype H] [IsCyclic H]
    (hcard : Nat.card H = r ^ a) (hba : b ≤ a) :
    (∑ x : {x : H // orderOf x ≤ r ^ b}, orderOf (x : H)) ≤ psiC (r ^ b) := by
  classical
  letI : CommGroup H := IsCyclic.commGroup
  let d : ℕ := r ^ b
  let K : Subgroup H := (powMonoidHom d : H →* H).ker
  have hlowmem : ∀ x : {x : H // orderOf x ≤ r ^ b}, (x : H) ∈ K := by
    intro x
    have hdivcard : orderOf (x : H) ∣ r ^ a := by
      rw [← hcard]
      exact orderOf_dvd_natCard (x : H)
    obtain ⟨i, hia, hi⟩ := (Nat.dvd_prime_pow hr).mp hdivcard
    have hib : i ≤ b := by
      have hle : r ^ i ≤ r ^ b := by
        rw [← hi]
        exact x.2
      exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hle
    have hdvd : orderOf (x : H) ∣ d := by
      rw [hi]
      exact Nat.pow_dvd_pow r hib
    rw [MonoidHom.mem_ker]
    change (x : H) ^ d = 1
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  let F : {x : H // orderOf x ≤ r ^ b} → K := fun x => ⟨(x : H), hlowmem x⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : K => (z : H)) hxy
  have hcompare := sum_le_sum_of_injective
    (fun x : {x : H // orderOf x ≤ r ^ b} => orderOf (x : H))
    (fun z : K => orderOf (z : H)) F hFinj (fun x => le_rfl)
  have hsumK : (∑ z : K, orderOf (z : H)) = psi K := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro z _
    exact Subgroup.orderOf_coe z
  have hAAI : psi K ≤ psiC (Nat.card K) := by
    have h := aaiStatement_proved (H := K)
    rwa [← Nat.card_eq_fintype_card] at h
  have hcardK : Nat.card K = r ^ b := by
    calc
      Nat.card K = (Nat.card H).gcd d := by
        dsimp [K]
        exact IsCyclic.card_powMonoidHom_ker H d
      _ = r ^ b := by
        rw [hcard]
        have hdvd : r ^ b ∣ r ^ a := Nat.pow_dvd_pow r hba
        exact Nat.gcd_eq_right hdvd
  calc
    (∑ x : {x : H // orderOf x ≤ r ^ b}, orderOf (x : H))
        ≤ ∑ z : K, orderOf (z : H) := hcompare
    _ = psi K := hsumK
    _ ≤ psiC (Nat.card K) := hAAI
    _ = psiC (r ^ b) := by rw [hcardK]

/-- Overcounting the orders of prime-power elements below the top exponent by
the Sylow subgroups.  Unlike the crude bound by the full Sylow value, cyclicity
of the Sylow subgroup gives the lower cyclic prime-power value. -/
theorem sum_orderOf_lowPrimePower_le_cardSylow_mul_psiC {r a b : ℕ} (hr : r.Prime)
    (P₀ : Sylow r G) (hP₀cyc : IsCyclic P₀)
    (ha : a = (Nat.card G).factorization r) (hba : b ≤ a) :
    (∑ y : LowPrimePowerElement r b G, orderOf (y : G)) ≤
      Nat.card (Sylow r G) * psiC (r ^ b) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Finite (Sylow r G) :=
    Finite.of_injective (fun Q : Sylow r G => (Q : Subgroup G)) (fun x y h => Sylow.ext h)
  let T := Σ Q : Sylow r G, {x : Q // orderOf (x : Q) ≤ r ^ b}
  have chooseQspec : ∀ y : LowPrimePowerElement r b G, ∃ Q : Sylow r G,
      Subgroup.zpowers (y : G) ≤ (Q : Subgroup G) := by
    intro y
    exact (isPGroup_zpowers_of_primePower (G := G) y.2.1).exists_le_sylow
  let chooseQ : LowPrimePowerElement r b G → Sylow r G := fun y =>
    Classical.choose (chooseQspec y)
  have hchoose : ∀ y : LowPrimePowerElement r b G,
      Subgroup.zpowers (y : G) ≤ ((chooseQ y : Sylow r G) : Subgroup G) := fun y =>
    Classical.choose_spec (chooseQspec y)
  let F : LowPrimePowerElement r b G → T := fun y =>
    ⟨chooseQ y, ⟨⟨(y : G), hchoose y (Subgroup.mem_zpowers _)⟩, by
      rw [← Subgroup.orderOf_coe (⟨(y : G), hchoose y (Subgroup.mem_zpowers _)⟩ : chooseQ y)]
      exact y.2.2⟩⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : T => ((z.2.1 : z.1) : G)) hxy
  have hcompare := sum_le_sum_of_injective
    (fun y : LowPrimePowerElement r b G => orderOf (y : G))
    (fun z : T => orderOf (((z.2.1 : z.1) : G))) F hFinj (fun y => le_rfl)
  have hsumT : (∑ z : T, orderOf (((z.2.1 : z.1) : G))) =
      ∑ Q : Sylow r G,
        ∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf ((x : Q) : G) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  have hboundQ : ∀ Q : Sylow r G,
      (∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf ((x : Q) : G)) ≤
        psiC (r ^ b) := by
    intro Q
    have hQcyc : IsCyclic Q := isCyclic_sylow_of_exists_cyclic G hr hP₀cyc Q
    haveI := hQcyc
    have hcardQ : Nat.card (Q : Subgroup G) = r ^ a := by
      rw [ha]
      exact Sylow.card_eq_multiplicity Q
    have hcoerce :
        (∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf ((x : Q) : G)) =
          ∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf (x : Q) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      exact Subgroup.orderOf_coe (x : Q)
    calc
      (∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf ((x : Q) : G))
          = ∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf (x : Q) := hcoerce
      _ ≤ psiC (r ^ b) := sum_orderOf_low_power_le_psiC_pow (H := Q) hr hcardQ hba
  calc
    (∑ y : LowPrimePowerElement r b G, orderOf (y : G)) ≤
        ∑ z : T, orderOf (((z.2.1 : z.1) : G)) := hcompare
    _ = ∑ Q : Sylow r G,
          ∑ x : {x : Q // orderOf (x : Q) ≤ r ^ b}, orderOf ((x : Q) : G) := hsumT
    _ ≤ ∑ _Q : Sylow r G, psiC (r ^ b) := Finset.sum_le_sum fun Q _ => hboundQ Q
    _ = Nat.card (Sylow r G) * psiC (r ^ b) := by
      rw [Finset.sum_const, Finset.card_univ]
      simp [Nat.card_eq_fintype_card]

/-- A maximal-order `r`-power element generates every Sylow subgroup containing
it, so its centralizer index in the Burnside complement is exactly the number
of Sylow subgroups. -/
theorem centralizerIn_zpowers_index_eq_cardSylow_of_order_eq_factorization {r : ℕ}
    (hr : r.Prime) (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i)
    (hyord : orderOf y = r ^ (Nat.card G).factorization r) :
    (centralizerIn (Subgroup.zpowers y) ((MonoidHom.transferSylow P hNC).ker)).index =
      Nat.card (Sylow r G) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let a : ℕ := (Nat.card G).factorization r
  obtain ⟨Q, hQle⟩ := (isPGroup_zpowers_of_primePower (G := G) hy).exists_le_sylow
  have hcardQ : Nat.card (Q : Subgroup G) = r ^ a := by
    dsimp [a]
    exact Sylow.card_eq_multiplicity Q
  have hgen : Subgroup.zpowers y = (Q : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hQle
    have hcard : Nat.card (Q : Subgroup G) = Nat.card (Subgroup.zpowers y) := by
      calc
        Nat.card (Q : Subgroup G) = r ^ a := hcardQ
        _ = orderOf y := hyord.symm
        _ = Nat.card (Subgroup.zpowers y) := (Nat.card_zpowers y).symm
    exact Nat.le_of_eq hcard
  calc
    (centralizerIn (Subgroup.zpowers y) ((MonoidHom.transferSylow P hNC).ker)).index
        = (centralizerIn (Q : Subgroup G) ((MonoidHom.transferSylow P hNC).ker)).index := by
          rw [hgen]
    _ = Nat.card (Sylow r G) :=
      centralizerIn_index_eq_card_sylow_of_sylow (G := G) hr P Q hNC

/-- A positive odd integer congruent to one modulo an odd prime and exceeding
one is at least `2r+1`. -/
lemma two_mul_add_one_le_of_modEq_one_odd {r t : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : t ≡ 1 [MOD r]) (ht1 : 1 < t) (htodd : ¬ 2 ∣ t) :
    2 * r + 1 ≤ t := by
  have hrdvd : r ∣ t - 1 := hmod.symm.dvd'
  obtain ⟨m, hm⟩ := hrdvd
  have hrpos : 0 < r := hr.pos
  have hmpos : 0 < m := by
    by_contra hz
    have hmz : m = 0 := by omega
    rw [hmz, mul_zero] at hm
    omega
  have ht_eq : t = r * m + 1 := by omega
  have hmn1 : m ≠ 1 := by
    intro hm1
    have hrodd : Odd r := hr.odd_of_ne_two hr2
    obtain ⟨w, hw⟩ := hrodd
    apply htodd
    rw [hm1, mul_one, hw] at ht_eq
    use w + 1
    omega
  have hmge : 2 ≤ m := by omega
  have hrm : r * 2 ≤ r * m := Nat.mul_le_mul_left r hmge
  omega

/-- A prime-power order strictly below the top Sylow exponent is bounded by
the preceding power. -/
lemma orderOf_le_pred_pow_of_prime_power_ne_top {r a : ℕ} (hr : r.Prime)
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i)
    (hdvd : orderOf y ∣ r ^ a)
    (hne : orderOf y ≠ r ^ a) (ha : 0 < a) :
    orderOf y ≤ r ^ (a - 1) := by
  obtain ⟨i, hi⟩ := hy
  rw [hi] at hdvd hne ⊢
  have hia : i ≤ a := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hdvd
  have hlt : i < a := by
    exact lt_of_le_of_ne hia fun hiaeq => hne (by rw [hiaeq])
  have hle : i ≤ a - 1 := Nat.le_pred_of_lt hlt
  exact Nat.pow_le_pow_right hr.pos hle



/-- A congruence to one modulo `r` cannot occur at an integer strictly between
one and `r`. -/
lemma not_one_lt_and_lt_of_modEq_one {r t : ℕ} (hr : r.Prime)
    (hmod : t ≡ 1 [MOD r]) (ht1 : 1 < t) (htr : t < r) : False := by
  have hrdvd : r ∣ t - 1 := hmod.symm.dvd'
  have hpos : 0 < t - 1 := by omega
  have hle : r ≤ t - 1 := Nat.le_of_dvd hpos hrdvd
  omega

/-- The per-centralizer consequence of the weighted divisor estimate: once
the index is at least `2r+1`, the corresponding cyclic sum is bounded by the
scaled smallest-prime error factor. -/
lemma psiC_div_le_base_sq_scaled {q r s t : ℕ}
    (hq : q.Prime) (hs0 : s ≠ 0) (htdvd : t ∣ s)
    (ht1 : 1 < t) (htnp : ¬ t.Prime)
    (hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ)
    (htge : 2 * r + 1 ≤ t) :
    (psiC (s / t) : ℚ) ≤
      (((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4) * (psiC s : ℚ) / (2 * r + 1) := by
  let E : ℚ := ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4
  have hweighted : (t : ℚ) * (psiC (s / t) : ℚ) / psiC s ≤ E := by
    dsimp [E]
    exact weighted_psiC_ratio_le_base_sq hq hs0 htdvd ht1 htnp hqmin
  have hYpos : (0 : ℚ) < psiC s := by
    exact_mod_cast psiC_pos hs0
  have htposNat : 0 < t := by omega
  have htpos : (0 : ℚ) < t := by exact_mod_cast htposNat
  have hbaseposNat : 0 < 2 * r + 1 := by omega
  have hbasepos : (0 : ℚ) < 2 * r + 1 := by exact_mod_cast hbaseposNat
  have hw' : (t : ℚ) * (psiC (s / t) : ℚ) ≤ E * psiC s := by
    exact (div_le_iff₀ hYpos).mp hweighted
  have hstep : (psiC (s / t) : ℚ) ≤ E * psiC s / (t : ℚ) := by
    rw [le_div_iff₀ htpos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hw'
  have hnumnonneg : 0 ≤ E * (psiC s : ℚ) := by
    dsimp [E]
    positivity
  have hdenle : (2 * r + 1 : ℚ) ≤ t := by exact_mod_cast htge
  have hstep2 : E * (psiC s : ℚ) / (t : ℚ) ≤
      E * (psiC s : ℚ) / (2 * r + 1) := by
    exact div_le_div_of_nonneg_left hnumnonneg hbasepos hdenle
  exact hstep.trans hstep2

/-- The central `r`-subgroup inside a non-normal Sylow subgroup has strictly
smaller exponent than the Sylow subgroup, formulated with non-normality as the
non-uniqueness of the Sylow subgroup. -/
theorem exists_card_center_inf_sylow_pow_lt_of_card_sylow_ne_one {r : ℕ} (hr : r.Prime)
    (P : Sylow r G) (hcountne : Nat.card (Sylow r G) ≠ 1) :
    ∃ e : ℕ, e < (Nat.card G).factorization r ∧
      Nat.card ↥((Subgroup.center G) ⊓ (P : Subgroup G)) = r ^ e := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  have hZne : Zr ≠ (P : Subgroup G) := by
    intro hZP
    have hPcenter : (P : Subgroup G) ≤ Subgroup.center G := by
      rw [← hZP]
      exact inf_le_left
    have hPnormal : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hPcenter
    letI := Sylow.unique_of_normal P hPnormal
    have hone : Nat.card (Sylow r G) = 1 := Nat.card_unique
    exact hcountne hone
  have hZle : Zr ≤ (P : Subgroup G) := inf_le_right
  have hZpg : IsPGroup r Zr :=
    P.isPGroup.of_injective (Subgroup.inclusion hZle) (Subgroup.inclusion_injective hZle)
  let a : ℕ := (Nat.card G).factorization r
  obtain ⟨e, he⟩ := hZpg.exists_card_eq
  use e
  have hcardP : Nat.card (P : Subgroup G) = r ^ a := by
    dsimp [a]
    exact Sylow.card_eq_multiplicity P
  have hdvd : Nat.card Zr ∣ Nat.card (P : Subgroup G) :=
    Subgroup.card_dvd_of_injective (Subgroup.inclusion hZle) (Subgroup.inclusion_injective hZle)
  have hcardle : Nat.card Zr ≤ Nat.card (P : Subgroup G) :=
    Nat.le_of_dvd (Nat.card_pos) hdvd
  have hcardne : Nat.card Zr ≠ Nat.card (P : Subgroup G) := by
    intro hcard
    exact hZne (Subgroup.eq_of_le_of_card_ge hZle (Nat.le_of_eq hcard.symm))
  have hcardlt : Nat.card Zr < Nat.card (P : Subgroup G) :=
    lt_of_le_of_ne hcardle hcardne
  constructor
  · rw [he, hcardP] at hcardlt
    exact (Nat.pow_lt_pow_iff_right hr.one_lt).mp hcardlt
  · exact he

/-- The filtered form of the lower-order Sylow overcounting bound. -/
theorem sum_orderOf_primePower_filter_le_cardSylow_mul_psiC {r a b : ℕ} (hr : r.Prime)
    (P₀ : Sylow r G) (hP₀cyc : IsCyclic P₀)
    (ha : a = (Nat.card G).factorization r) (hba : b ≤ a) :
    (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
          (fun y => orderOf (((y : PrimePowerElement r G) : G)) ≤ r ^ b),
        orderOf (y : G)) ≤
      Nat.card (Sylow r G) * psiC (r ^ b) := by
  classical
  let FE := {y : PrimePowerElement r G // orderOf (((y : PrimePowerElement r G) : G)) ≤ r ^ b}
  have hrewrite :
      (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
            (fun y => orderOf (((y : PrimePowerElement r G) : G)) ≤ r ^ b),
          orderOf (y : G)) =
        ∑ y : FE, orderOf ((y : PrimePowerElement r G) : G) := by
    exact Finset.sum_subtype _ (fun x => by simp) _
  let F : FE → LowPrimePowerElement r b G := fun y =>
    ⟨((y : PrimePowerElement r G) : G), ⟨(y : PrimePowerElement r G).2, y.2⟩⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : LowPrimePowerElement r b G => (z : G)) hxy
  have hcompare := sum_le_sum_of_injective
    (fun y : FE => orderOf ((y : PrimePowerElement r G) : G))
    (fun z : LowPrimePowerElement r b G => orderOf (z : G)) F hFinj (fun y => le_rfl)
  rw [hrewrite]
  exact hcompare.trans
    (sum_orderOf_lowPrimePower_le_cardSylow_mul_psiC (G := G) hr P₀ hP₀cyc ha hba)

/-- Central prime-power elements contribute at most the product of the sums
over the central `r`-subgroup and the Burnside complement. -/
theorem sum_central_primePower_weighted_le {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
          (fun y => ((y : PrimePowerElement r G) : G) ∈ Subgroup.center G),
        orderOf (y : G) *
          psi (centralizerIn (Subgroup.zpowers (y : G))
            ((MonoidHom.transferSylow P hNC).ker))) ≤
      psi ↥((Subgroup.center G) ⊓ (P : Subgroup G)) *
        psi ((MonoidHom.transferSylow P hNC).ker) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  let REl := PrimePowerElement r G
  let central (y : REl) : Prop := (y : G) ∈ Subgroup.center G
  let C (y : REl) : Subgroup M := centralizerIn (Subgroup.zpowers (y : G)) M
  have hcentral_eq : (∑ y ∈ (Finset.univ : Finset REl).filter central,
      orderOf (y : G) * psi (C y)) =
        (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G)) * psi M := by
    calc
      (∑ y ∈ (Finset.univ : Finset REl).filter central,
          orderOf (y : G) * psi (C y))
          = ∑ y ∈ (Finset.univ : Finset REl).filter central,
            orderOf (y : G) * psi M := by
        refine Finset.sum_congr rfl ?_
        intro y hyf
        have hyc : central y := (Finset.mem_filter.mp hyf).2
        have htop : C y = ⊤ := by
          apply top_le_iff.mp
          intro m _
          rw [mem_centralizerIn]
          intro x
          have hxcentral : (x : G) ∈ Subgroup.center G :=
            Subgroup.zpowers_le.mpr hyc x.2
          exact ((Subgroup.mem_center_iff.mp hxcentral) ((m : M) : G)).symm
        rw [htop, psi_mulEquiv (Subgroup.topEquiv (G := M))]
      _ = (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G)) * psi M := by
        rw [Finset.sum_mul]
  have hcentral_order_bound :
      (∑ y ∈ (Finset.univ : Finset REl).filter central, orderOf (y : G)) ≤ psi Zr := by
    simpa [REl, Zr, central] using
      sum_orderOf_central_primePower_le_psi_center_inf_sylow (G := G) hr P
  rw [hcentral_eq]
  exact Nat.mul_le_mul_right (psi M) hcentral_order_bound

/-- Maximal-order prime-power elements contribute at most the number of Sylow
subgroups times the top cyclic value and the centralizer-complement value. -/
theorem sum_generator_primePower_weighted_le {r : ℕ} (hr : r.Prime)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
          (fun y => ¬ (((y : PrimePowerElement r G) : G) ∈ Subgroup.center G) ∧
            orderOf (((y : PrimePowerElement r G) : G)) =
              r ^ (Nat.card G).factorization r),
        orderOf (y : G) *
          psi (centralizerIn (Subgroup.zpowers (y : G))
            ((MonoidHom.transferSylow P hNC).ker))) ≤
      Nat.card (Sylow r G) * psiC (r ^ (Nat.card G).factorization r) *
        psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) /
          Nat.card (Sylow r G)) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let n : ℕ := Nat.card (Sylow r G)
  let a : ℕ := (Nat.card G).factorization r
  let s : ℕ := Nat.card M
  let REl := PrimePowerElement r G
  let C (y : REl) : Subgroup M := centralizerIn (Subgroup.zpowers (y : G)) M
  let genfilt : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => ¬ (((y : PrimePowerElement r G) : G) ∈ Subgroup.center G) ∧
      orderOf (((y : PrimePowerElement r G) : G)) = r ^ a)
  have hterm : ∀ y ∈ genfilt,
      orderOf (y : G) * psi (C y) ≤ orderOf (y : G) * psiC (s / n) := by
    intro y hyf
    have hyprops := (Finset.mem_filter.mp hyf).2
    have hyord : orderOf (y : G) = r ^ a := by
      dsimp [a] at hyprops ⊢
      exact hyprops.2
    have hidx : (C y).index = n := by
      dsimp [C, n, M, a]
      exact centralizerIn_zpowers_index_eq_cardSylow_of_order_eq_factorization
        (G := G) hr P hNC y.2 hyord
    have hcardrel : Nat.card (C y) * n = s := by
      dsimp [s]
      rw [← hidx]
      exact (C y).card_mul_index
    have hnne : n ≠ 0 := by
      have hnpos : 0 < n := by
        dsimp [n]
        exact Nat.card_pos
      omega
    have hcardC : Nat.card (C y) = s / n :=
      Nat.eq_div_of_mul_eq_left hnne hcardrel
    have hpsiAAI : psi (C y) ≤ psiC (Nat.card (C y)) := by
      have h := aaiStatement_proved (H := C y)
      rwa [← Nat.card_eq_fintype_card] at h
    rw [hcardC] at hpsiAAI
    exact Nat.mul_le_mul_left (orderOf (y : G)) hpsiAAI
  have horder_subset :
      (∑ y ∈ genfilt, orderOf (y : G)) ≤ ∑ y : REl, orderOf (y : G) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => Nat.zero_le _
  have htotal := sum_orderOf_primePower_le_cardSylow_mul_psiC (G := G) hr
  have horder_bound : (∑ y ∈ genfilt, orderOf (y : G)) ≤ n * psiC (r ^ a) := by
    dsimp [n, a]
    exact horder_subset.trans htotal
  calc
    (∑ y ∈ genfilt, orderOf (y : G) * psi (C y))
        ≤ ∑ y ∈ genfilt, orderOf (y : G) * psiC (s / n) :=
      Finset.sum_le_sum hterm
    _ = (∑ y ∈ genfilt, orderOf (y : G)) * psiC (s / n) := by
      rw [Finset.sum_mul]
    _ ≤ (n * psiC (r ^ a)) * psiC (s / n) :=
      Nat.mul_le_mul_right (psiC (s / n)) horder_bound
    _ = n * psiC (r ^ a) * psiC (s / n) := rfl

/-- The weighted-divisor estimate applied to the centralizer of a noncentral
prime-power element. -/
theorem psi_centralizerIn_zpowers_le_base_sq_scaled_of_noncentral {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    {y : G} (hy : ∃ i : ℕ, orderOf y = r ^ i)
    (hyNC : y ∉ Subgroup.center G) :
    (psi (centralizerIn (Subgroup.zpowers y)
        ((MonoidHom.transferSylow P hNC).ker)) : ℚ) ≤
      (((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4) *
        (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker)) : ℚ) /
          (2 * r + 1) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let n : ℕ := Nat.card (Sylow r G)
  let s : ℕ := Nat.card M
  let C : Subgroup M := centralizerIn (Subgroup.zpowers y) M
  let t : ℕ := C.index
  have hmod : t ≡ 1 [MOD r] := by
    dsimp [t, C, M]
    exact centralizerIn_zpowers_index_modEq_one (G := G) hr P hNC hy
  have hproper : C ≠ ⊤ := by
    dsimp [C, M]
    exact centralizerIn_zpowers_ne_top_of_not_mem_center (G := G) hr P hNC hy hyNC
  have htpos : 0 < t := by
    dsimp [t]
    exact Subgroup.index_pos
  have htne1 : t ≠ 1 := by
    intro h1
    exact hproper (Subgroup.index_eq_one.mp h1)
  have ht1 : 1 < t := by omega
  obtain ⟨Q, hQle⟩ := (isPGroup_zpowers_of_primePower (G := G) hy).exists_le_sylow
  let CQ : Subgroup M := centralizerIn (Q : Subgroup G) M
  have hCQle : CQ ≤ C := by
    intro m hm
    rw [mem_centralizerIn] at hm ⊢
    intro x
    exact hm ⟨(x : G), hQle x.2⟩
  have hdivCQ : t ∣ CQ.index := by
    dsimp [t]
    exact Subgroup.index_dvd_of_le hCQle
  have hCQindex : CQ.index = n := by
    dsimp [CQ, n, M]
    exact centralizerIn_index_eq_card_sylow_of_sylow (G := G) hr P Q hNC
  have htdvdn : t ∣ n := by
    rw [← hCQindex]
    exact hdivCQ
  have htdvd : t ∣ s := by
    dsimp [s, t]
    use Nat.card C
    exact C.index_mul_card.symm
  have hMdvdG : s ∣ Fintype.card G := by
    have hnatdvd : Nat.card M ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
    simpa [s] using hnatdvd
  have htodd : ¬ 2 ∣ t := by
    intro h2
    exact hodd ((h2.trans htdvd).trans hMdvdG)
  have hr2 : r ≠ 2 := by
    intro hreq
    subst hreq
    exact hodd hrdvd
  have htge : 2 * r + 1 ≤ t :=
    two_mul_add_one_le_of_modEq_one_odd hr hr2 hmod ht1 htodd
  have hs0 : s ≠ 0 := by
    have hspos : 0 < s := by
      dsimp [s]
      exact Finite.card_pos
    omega
  have hMnot : ¬ r ∣ s := by
    simpa [s, M] using MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have htnp : ¬ t.Prime := by
    intro htprime
    have htdvdG : t ∣ Fintype.card G := htdvd.trans hMdvdG
    have htbound : t ≤ r := (hmin t htprime htdvdG).2
    have htner : t ≠ r := by
      intro htr
      apply hMnot
      rw [← htr]
      exact htdvd
    have htlt : t < r := lt_of_le_of_ne htbound htner
    exact not_one_lt_and_lt_of_modEq_one hr hmod ht1 htlt
  have hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ := by
    intro ℓ hℓ hdvd
    exact (hmin ℓ hℓ (hdvd.trans hMdvdG)).1
  have hcardrel : Nat.card C * t = s := by
    dsimp [s, t]
    exact C.card_mul_index
  have htne0 : t ≠ 0 := by omega
  have hcardC : Nat.card C = s / t :=
    Nat.eq_div_of_mul_eq_left htne0 hcardrel
  have hpsiAAI : psi C ≤ psiC (s / t) := by
    have h0 : psi C ≤ psiC (Nat.card C) := by
      have h := aaiStatement_proved (H := C)
      rwa [← Nat.card_eq_fintype_card] at h
    rwa [hcardC] at h0
  have hpsiQ : (psi C : ℚ) ≤ psiC (s / t) := by
    exact_mod_cast hpsiAAI
  have hfactor := psiC_div_le_base_sq_scaled (q := q) (r := r) (s := s) (t := t)
    hq hs0 htdvd ht1 htnp hqmin htge
  have hrewrite :
      (psi (centralizerIn (Subgroup.zpowers y)
          ((MonoidHom.transferSylow P hNC).ker)) : ℚ) = (psi C : ℚ) := rfl
  rw [hrewrite]
  exact hpsiQ.trans hfactor

/-- Lower-order noncentral prime-power elements contribute the inverse cyclic
ratio times the small weighted-divisor error term. -/
theorem sum_low_primePower_weighted_le_rat {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (∑ y ∈ (Finset.univ : Finset (PrimePowerElement r G)).filter
          (fun y => ¬ (((y : PrimePowerElement r G) : G) ∈ Subgroup.center G) ∧
            orderOf (((y : PrimePowerElement r G) : G)) ≠
              r ^ (Nat.card G).factorization r),
        (orderOf (y : G) : ℚ) *
          (psi (centralizerIn (Subgroup.zpowers (y : G))
            ((MonoidHom.transferSylow P hNC).ker)) : ℚ)) ≤
      (Nat.card (Sylow r G) : ℚ) *
        (psiC (r ^ ((Nat.card G).factorization r - 1)) : ℚ) *
        ((((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4) *
          (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker)) : ℚ) /
            (2 * r + 1)) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let n : ℕ := Nat.card (Sylow r G)
  let a : ℕ := (Nat.card G).factorization r
  let s : ℕ := Nat.card M
  let REl := PrimePowerElement r G
  let C (y : REl) : Subgroup M := centralizerIn (Subgroup.zpowers (y : G)) M
  let E : ℚ := ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4
  let B : ℚ := E * (psiC s : ℚ) / (2 * r + 1)
  let lowfilt : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => ¬ (((y : PrimePowerElement r G) : G) ∈ Subgroup.center G) ∧
      orderOf (((y : PrimePowerElement r G) : G)) ≠ r ^ a)
  have hterm : ∀ y ∈ lowfilt,
      (orderOf (y : G) : ℚ) * (psi (C y) : ℚ) ≤
        (orderOf (y : G) : ℚ) * B := by
    intro y hyf
    have hyNC : ¬ (((y : PrimePowerElement r G) : G) ∈ Subgroup.center G) :=
      (Finset.mem_filter.mp hyf).2.1
    have hfactor := psi_centralizerIn_zpowers_le_base_sq_scaled_of_noncentral
      (G := G) hq hr hodd hmin hrdvd P hNC y.2 hyNC
    have hfactorB : (psi (C y) : ℚ) ≤ B := by
      dsimp [C, B, E, s, M]
      exact hfactor
    exact mul_le_mul_of_nonneg_left hfactorB (by positivity)
  have ha_pos : 0 < a := by
    dsimp [a]
    have hrdvdNat : r ∣ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using hrdvd
    have hcardne : Nat.card G ≠ 0 := Nat.card_pos.ne'
    exact Nat.Prime.factorization_pos_of_dvd hr hcardne hrdvdNat
  have hloworder : ∀ y ∈ lowfilt,
      orderOf (y : G) ≤ r ^ (a - 1) := by
    intro y hyf
    have hyne : orderOf (y : G) ≠ r ^ a := by
      dsimp [a] at hyf ⊢
      exact (Finset.mem_filter.mp hyf).2.2
    obtain ⟨Q, hQle⟩ := (isPGroup_zpowers_of_primePower (G := G) y.2).exists_le_sylow
    have hymem : (y : G) ∈ (Q : Subgroup G) := hQle (Subgroup.mem_zpowers _)
    let yQ : Q := ⟨(y : G), hymem⟩
    have hdvd0 : orderOf yQ ∣ Nat.card (Q : Subgroup G) := orderOf_dvd_natCard yQ
    have hcoe : orderOf yQ = orderOf (y : G) := (Subgroup.orderOf_coe yQ).symm
    have hcardQ : Nat.card (Q : Subgroup G) = r ^ a := by
      dsimp [a]
      exact Sylow.card_eq_multiplicity Q
    have hdvd : orderOf (y : G) ∣ r ^ a := by
      rwa [hcoe, hcardQ] at hdvd0
    exact orderOf_le_pred_pow_of_prime_power_ne_top (G := G) hr y.2 hdvd hyne ha_pos
  let loworderfilt : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => orderOf (((y : PrimePowerElement r G) : G)) ≤ r ^ (a - 1))
  have hsubset : lowfilt ⊆ loworderfilt := by
    intro y hy
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ y, hloworder y hy⟩
  have horder_subset :
      (∑ y ∈ lowfilt, orderOf (y : G)) ≤ ∑ y ∈ loworderfilt, orderOf (y : G) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset fun x _ _ => Nat.zero_le _
  have hlowtotal : (∑ y ∈ loworderfilt, orderOf (y : G)) ≤
      n * psiC (r ^ (a - 1)) := by
    dsimp [loworderfilt, n, a]
    exact sum_orderOf_primePower_filter_le_cardSylow_mul_psiC (G := G)
      hr P hPcyclic rfl (Nat.sub_le a 1)
  have horder_bound_nat : (∑ y ∈ lowfilt, orderOf (y : G)) ≤
      n * psiC (r ^ (a - 1)) := horder_subset.trans hlowtotal
  have horder_bound : ((∑ y ∈ lowfilt, orderOf (y : G)) : ℚ) ≤
      (n : ℚ) * psiC (r ^ (a - 1)) := by
    exact_mod_cast horder_bound_nat
  have hBnonneg : 0 ≤ B := by
    dsimp [B, E]
    positivity
  calc
    (∑ y ∈ lowfilt, (orderOf (y : G) : ℚ) * (psi (C y) : ℚ))
        ≤ ∑ y ∈ lowfilt, (orderOf (y : G) : ℚ) * B :=
      Finset.sum_le_sum hterm
    _ = (∑ y ∈ lowfilt, (orderOf (y : G) : ℚ)) * B := by
      rw [Finset.sum_mul]
    _ = ((∑ y ∈ lowfilt, orderOf (y : G)) : ℚ) * B := by
      norm_num
    _ ≤ ((n : ℚ) * psiC (r ^ (a - 1))) * B := by
      exact mul_le_mul_of_nonneg_right horder_bound hBnonneg
    _ = (n : ℚ) * psiC (r ^ (a - 1)) * B := rfl

/-- The exact centralizer index occurring at generators of Sylow subgroups
satisfies the weighted divisor estimate. -/
theorem weighted_psiC_cardSylow_ratio_le_base_sq {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcountne : Nat.card (Sylow r G) ≠ 1) :
    (Nat.card (Sylow r G) : ℚ) *
        (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) /
          Nat.card (Sylow r G)) : ℚ) /
          (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker)) : ℚ) ≤
      ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let n : ℕ := Nat.card (Sylow r G)
  let s : ℕ := Nat.card M
  have hCQindex : (centralizerIn (P : Subgroup G) M).index = n := by
    dsimp [n, M]
    exact centralizerIn_index_eq_card_sylow_of_sylow (G := G) hr P P hNC
  have hlag : (centralizerIn (P : Subgroup G) M).index *
      Nat.card (centralizerIn (P : Subgroup G) M) = s := by
    dsimp [s]
    exact (centralizerIn (P : Subgroup G) M).index_mul_card
  rw [hCQindex] at hlag
  have hndvd : n ∣ s := ⟨Nat.card (centralizerIn (P : Subgroup G) M), hlag.symm⟩
  have hMdvdG : s ∣ Fintype.card G := by
    have hnatdvd : Nat.card M ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
    simpa [s] using hnatdvd
  have hs0 : s ≠ 0 := by
    have hspos : 0 < s := by
      dsimp [s]
      exact Finite.card_pos
    omega
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.card_pos
  have hn1 : 1 < n := by omega
  have hnodd : ¬ 2 ∣ n := by
    intro h2
    exact hodd ((h2.trans hndvd).trans hMdvdG)
  have hr2 : r ≠ 2 := by
    intro hreq
    subst hreq
    exact hodd hrdvd
  have hmod : n ≡ 1 [MOD r] := by
    dsimp [n]
    exact card_sylow_modEq_one r G
  have hMnot : ¬ r ∣ s := by
    simpa [s, M] using MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hnnp : ¬ n.Prime := by
    intro hnprime
    have hndvdG : n ∣ Fintype.card G := hndvd.trans hMdvdG
    have hnbound : n ≤ r := (hmin n hnprime hndvdG).2
    have hnner : n ≠ r := by
      intro hnr
      apply hMnot
      rw [← hnr]
      exact hndvd
    have hnlt : n < r := lt_of_le_of_ne hnbound hnner
    exact not_one_lt_and_lt_of_modEq_one hr hmod hn1 hnlt
  have hqmin : ∀ ℓ, ℓ.Prime → ℓ ∣ s → q ≤ ℓ := by
    intro ℓ hℓ hdvd
    exact (hmin ℓ hℓ (hdvd.trans hMdvdG)).1
  exact weighted_psiC_ratio_le_base_sq hq hs0 hndvd hn1 hnnp hqmin

/-- Numerator form of the refined non-normal cyclic-Sylow estimate. -/
theorem psi_le_refined_nonnormal_sylow_terms {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    (psi G : ℚ) ≤
      (psi ↥((Subgroup.center G) ⊓ (P : Subgroup G)) : ℚ) *
          psi ((MonoidHom.transferSylow P hNC).ker) +
        (Nat.card (Sylow r G) : ℚ) *
          (psiC (r ^ (Nat.card G).factorization r) : ℚ) *
          (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker) /
            Nat.card (Sylow r G)) : ℚ) +
        (Nat.card (Sylow r G) : ℚ) *
          (psiC (r ^ ((Nat.card G).factorization r - 1)) : ℚ) *
          ((((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4) *
            (psiC (Nat.card ((MonoidHom.transferSylow P hNC).ker)) : ℚ) /
              (2 * r + 1)) := by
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
  let central (y : REl) : Prop := ((y : PrimePowerElement r G) : G) ∈ Subgroup.center G
  let isgen (y : REl) : Prop :=
    orderOf (((y : PrimePowerElement r G) : G)) = r ^ a
  let FC : Finset REl := (Finset.univ : Finset REl).filter central
  let FNC : Finset REl := (Finset.univ : Finset REl).filter (fun y => ¬ central y)
  let FG : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => ¬ central y ∧ isgen y)
  let FL : Finset REl := (Finset.univ : Finset REl).filter
    (fun y => ¬ central y ∧ ¬ isgen y)
  have hoverNat := psi_le_sum_primePower_centralizer
    (G := G) hr P hNC
  have hover : (psi G : ℚ) ≤ ∑ y : REl, f y := by
    dsimp [f, C, M, REl]
    exact_mod_cast hoverNat
  have hCnat := sum_central_primePower_weighted_le (G := G) hr P hNC
  have hC : (∑ y ∈ FC, f y) ≤ (psi Zr : ℚ) * psi M := by
    dsimp [FC, f, C, M, Zr, central, REl]
    exact_mod_cast hCnat
  have hGnat := sum_generator_primePower_weighted_le (G := G) hr P hNC
  have hG : (∑ y ∈ FG, f y) ≤
      (n : ℚ) * psiC (r ^ a) * psiC (s / n) := by
    dsimp [FG, f, C, M, Zr, central, isgen, REl, n, a, s]
    exact_mod_cast hGnat
  have hL := sum_low_primePower_weighted_le_rat (G := G)
    hq hr hodd hmin hrdvd P hPcyclic hNC
  have hLbound : (∑ y ∈ FL, f y) ≤
      (n : ℚ) * psiC (r ^ (a - 1)) *
        ((((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4) * (psiC s : ℚ) / (2 * r + 1)) := by
    dsimp [FL, f, C, M, central, isgen, REl, n, a, s] at hL ⊢
    exact hL
  have hFGeq : FNC.filter isgen = FG := by
    ext y
    simp [FNC, FG, and_comm, and_left_comm, and_assoc]
  have hFLeq : FNC.filter (fun y => ¬ isgen y) = FL := by
    ext y
    simp [FNC, FL, and_comm, and_left_comm, and_assoc]
  have hsplitC :
      (∑ y ∈ FC, f y) + (∑ y ∈ FNC, f y) = ∑ y : REl, f y := by
    dsimp [FC, FNC]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ central f
  have hsplitNC0 := Finset.sum_filter_add_sum_filter_not FNC isgen f
  have hsplitNC :
      (∑ y ∈ FG, f y) + (∑ y ∈ FL, f y) = ∑ y ∈ FNC, f y := by
    rw [← hFGeq, ← hFLeq]
    exact hsplitNC0
  have htotal_eq : (∑ y : REl, f y) =
      (∑ y ∈ FC, f y) + (∑ y ∈ FG, f y) + (∑ y ∈ FL, f y) := by
    calc
      (∑ y : REl, f y) = (∑ y ∈ FC, f y) + (∑ y ∈ FNC, f y) := hsplitC.symm
      _ = (∑ y ∈ FC, f y) + ((∑ y ∈ FG, f y) + (∑ y ∈ FL, f y)) := by
        rw [hsplitNC]
      _ = (∑ y ∈ FC, f y) + (∑ y ∈ FG, f y) + (∑ y ∈ FL, f y) := by ring
  have htotal_le : (∑ y : REl, f y) ≤
      (psi Zr : ℚ) * psi M +
        (n : ℚ) * psiC (r ^ a) * psiC (s / n) +
        (n : ℚ) * psiC (r ^ (a - 1)) *
          ((((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4) * (psiC s : ℚ) / (2 * r + 1)) := by
    rw [htotal_eq]
    exact add_le_add (add_le_add hC hG) hLbound
  exact hover.trans htotal_le

/-- Refined form of the non-normal cyclic-Sylow estimate, separating central,
generating, and lower-order noncentral `r`-power elements. -/
theorem psiRatio_le_of_nonnormal_cyclic_sylow {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcountne : Nat.card (Sylow r G) ≠ 1) :
    psiRatio G ≤
      (psiC (r ^ ((Nat.card G).factorization r - 1)) : ℚ) /
          (psiC (r ^ ((Nat.card G).factorization r)) : ℚ) *
        (1 + (Nat.card (Sylow r G) : ℚ) / (2 * r + 1) *
          (((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4)) +
        ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := (MonoidHom.transferSylow P hNC).ker
  let Zr : Subgroup G := (Subgroup.center G) ⊓ (P : Subgroup G)
  let n : ℕ := Nat.card (Sylow r G)
  let a : ℕ := (Nat.card G).factorization r
  let s : ℕ := Nat.card M
  let A : ℚ := psi Zr
  let B : ℚ := psi M
  let X : ℚ := psiC (r ^ a)
  let Y : ℚ := psiC s
  let Z : ℚ := psiC (s / n)
  let W : ℚ := psiC (r ^ (a - 1))
  let E : ℚ := ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4
  let R : ℚ := W / X
  let base : ℚ := 2 * r + 1
  have hnum : (psi G : ℚ) ≤
      A * B + (n : ℚ) * X * Z +
        (n : ℚ) * W * (E * Y / base) := by
    simpa [A, B, X, Y, Z, W, E, R, base, M, Zr, n, a, s] using
      psi_le_refined_nonnormal_sylow_terms (G := G)
        hq hr hodd hmin hrdvd P hPcyclic hNC
  have hcomp : Subgroup.IsComplement' M P :=
    MonoidHom.ker_transferSylow_isComplement' P hNC
  have hcardP : Nat.card (P : Subgroup G) = r ^ a := by
    simpa [a] using Sylow.card_eq_multiplicity P
  have hcardNat : s * r ^ a = Nat.card G := by
    have hmul := hcomp.card_mul_card
    rwa [hcardP] at hmul
  have hcardFintype : Fintype.card G = s * r ^ a :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans hcardNat.symm
  have hMnot : ¬ r ∣ s := by
    simpa [s, M] using MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hrM : r.Coprime s := hr.coprime_iff_not_dvd.mpr hMnot
  have hcop : s.Coprime (r ^ a) := hrM.symm.pow_right a
  have hpsiCden : psiC (Fintype.card G) = psiC s * psiC (r ^ a) := by
    rw [hcardFintype]
    exact psiC_mul_coprime hcop
  have hspos_nat : 0 < s := by
    dsimp [s]
    exact Finite.card_pos
  have hs0 : s ≠ 0 := hspos_nat.ne'
  have hxne : X ≠ 0 := by
    dsimp [X]
    exact_mod_cast (psiC_pos (pow_pos hr.pos a).ne').ne'
  have hyne : Y ≠ 0 := by
    dsimp [Y]
    exact_mod_cast (psiC_pos hs0).ne'
  have hbase_ne : base ≠ 0 := by
    dsimp [base]
    positivity
  have hmaindiv : psiRatio G ≤
      (A * B + (n : ℚ) * X * Z + (n : ℚ) * W * (E * Y / base)) / (Y * X) := by
    rw [psiRatio, hpsiCden, Nat.cast_mul]
    have hdennonneg : 0 ≤ (psiC s : ℚ) * psiC (r ^ a) := by positivity
    exact div_le_div_of_nonneg_right hnum hdennonneg
  have halg : ∀ {A B X Y Z W e nn base : ℚ}, X ≠ 0 → Y ≠ 0 → base ≠ 0 →
      (A * B + nn * X * Z + nn * W * (e * Y / base)) / (Y * X) =
        (A / X) * (B / Y) + nn * Z / Y + (W / X) * (nn / base * e) := by
    intro A B X Y Z W e nn base hX hY hbase
    field_simp [hX, hY, hbase]
  have hdecomp :
      (A * B + (n : ℚ) * X * Z + (n : ℚ) * W * (E * Y / base)) / (Y * X) =
        (A / X) * (B / Y) + (n : ℚ) * Z / Y +
          (W / X) * ((n : ℚ) / base * E) :=
    halg hxne hyne hbase_ne
  have hBle1 : B / Y ≤ 1 := by
    have haai : psi M ≤ psiC (Nat.card M) := by
      have h := aaiStatement_proved (H := M)
      rwa [← Nat.card_eq_fintype_card] at h
    have haai' : psi M ≤ psiC s := by
      simpa [s] using haai
    dsimp [B, Y]
    exact div_le_one_of_le₀ (by exact_mod_cast haai') (by positivity)
  have hAoverXnonneg : 0 ≤ A / X := by positivity
  have hcentralweak : (A / X) * (B / Y) ≤ A / X := by
    calc
      (A / X) * (B / Y) ≤ (A / X) * 1 :=
        mul_le_mul_of_nonneg_left hBle1 hAoverXnonneg
      _ = A / X := by ring
  obtain ⟨e, helt, hcardZ⟩ :=
    exists_card_center_inf_sylow_pow_lt_of_card_sylow_ne_one (G := G) hr P hcountne
  have hcentraldrop : A / X ≤ R := by
    have hAaI : psi Zr ≤ psiC (r ^ e) := by
      have h0 : psi Zr ≤ psiC (Nat.card Zr) := by
        have h := aaiStatement_proved (H := Zr)
        rwa [← Nat.card_eq_fintype_card] at h
      have hcardZ' : Nat.card Zr = r ^ e := by
        simpa [Zr] using hcardZ
      rwa [hcardZ'] at h0
    have hstep1 : A / X ≤ (psiC (r ^ e) : ℚ) / X := by
      dsimp [A]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hAaI) (by positivity)
    have hce : e ≤ a - 1 := Nat.le_pred_of_lt helt
    have hmono : psiC (r ^ e) ≤ psiC (r ^ (a - 1)) :=
      psiC_prime_pow_mono hr hce
    have hstep2 : (psiC (r ^ e) : ℚ) / X ≤ R := by
      dsimp [R, W]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by positivity)
    exact hstep1.trans hstep2
  have hcentral : (A / X) * (B / Y) ≤ R := hcentralweak.trans hcentraldrop
  have hgen : (n : ℚ) * Z / Y ≤ E := by
    simpa [Z, Y, E, n, s, M] using
      weighted_psiC_cardSylow_ratio_le_base_sq (G := G)
        hq hr hodd hmin hrdvd P hNC hcountne
  calc
    psiRatio G ≤
        (A * B + (n : ℚ) * X * Z + (n : ℚ) * W * (E * Y / base)) / (Y * X) :=
      hmaindiv
    _ = (A / X) * (B / Y) + (n : ℚ) * Z / Y +
          (W / X) * ((n : ℚ) / base * E) := hdecomp
    _ ≤ R + E + R * ((n : ℚ) / base * E) := by
      have hWR : W / X = R := rfl
      rw [hWR]
      exact add_le_add (add_le_add hcentral hgen) le_rfl
    _ = R * (1 + (n : ℚ) / base * E) + E := by ring

/-- The uniform `τ(q)` consequence of the refined non-normal estimate, when
`r ≥ q + 2` and `n_r < q r`. -/
theorem psiRatio_le_tau {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hPcyclic : IsCyclic P)
    (hNC : (Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))
    (hcountne : Nat.card (Sylow r G) ≠ 1)
    (hcountlt : (Nat.card (Sylow r G) : ℚ) < q * r)
    (hrge : q + 2 ≤ r) :
    psiRatio G ≤ tau q := by
  let n : ℕ := Nat.card (Sylow r G)
  let a : ℕ := (Nat.card G).factorization r
  let R : ℚ := (psiC (r ^ (a - 1)) : ℚ) / (psiC (r ^ a) : ℚ)
  let E : ℚ := ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4
  have hrefined0 := psiRatio_le_of_nonnormal_cyclic_sylow (G := G)
    hq hr hodd hmin hrdvd P hPcyclic hNC hcountne
  have hrefined : psiRatio G ≤
      R * (1 + (n : ℚ) / (2 * r + 1) * E) + E := by
    simpa [n, a, R, E] using hrefined0
  have ha_pos : 0 < a := by
    dsimp [a]
    have hrdvdNat : r ∣ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using hrdvd
    have hcardne : Nat.card G ≠ 0 := Nat.card_pos.ne'
    exact Nat.Prime.factorization_pos_of_dvd hr hcardne hrdvdNat
  have hspow_ne : r ^ a ≠ 0 := pow_ne_zero a hr.ne_zero
  have hdvd : r ^ (a - 1) ∣ r ^ a := Nat.pow_dvd_pow r (Nat.sub_le a 1)
  have hquot : r ∣ r ^ a / r ^ (a - 1) := by
    rw [Nat.pow_div (Nat.sub_le a 1) hr.pos]
    have hexp : a - (a - 1) = 1 := by omega
    rw [hexp]
    simp
  have hRleInv : R ≤ 1 / ((r : ℚ) ^ 2 - r + 1) := by
    dsimp [R]
    exact psiC_div_le_inv_quad_of_prime_dvd_div hspow_ne hdvd hr hquot
  have hrgeQ : ((q : ℚ) + 2) ≤ r := by exact_mod_cast hrge
  have hfactor_nonneg :
      0 ≤ ((r : ℚ) - (q + 2)) * ((r : ℚ) + q + 1) := by
    exact mul_nonneg (sub_nonneg.mpr hrgeQ) (by positivity)
  have hfactored :
      ((r : ℚ) - (q + 2)) * ((r : ℚ) + q + 1) =
        ((r : ℚ) ^ 2 - r + 1) - ((q : ℚ) ^ 2 + 3 * q + 3) := by
    ring
  have hdenle : (q : ℚ) ^ 2 + 3 * q + 3 ≤ (r : ℚ) ^ 2 - r + 1 := by
    nlinarith
  have hdenqpos : (0 : ℚ) < (q : ℚ) ^ 2 + 3 * q + 3 := by positivity
  have hinvle : 1 / ((r : ℚ) ^ 2 - r + 1) ≤
      1 / ((q : ℚ) ^ 2 + 3 * q + 3) := by
    exact one_div_le_one_div_of_le hdenqpos hdenle
  have hRle : R ≤ 1 / ((q : ℚ) ^ 2 + 3 * q + 3) := hRleInv.trans hinvle
  have hcountlt' : (n : ℚ) < q * r := by
    dsimp [n]
    exact hcountlt
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hbasepos : (0 : ℚ) < 2 * r + 1 := by positivity
  have hscaled : (n : ℚ) < ((q : ℚ) / 2) * (2 * r + 1) := by
    nlinarith
  have hdivlt : (n : ℚ) / (2 * r + 1) < (q : ℚ) / 2 :=
    (div_lt_iff₀ hbasepos).mpr hscaled
  have hEnonneg : 0 ≤ E := by
    dsimp [E]
    positivity
  have hXle : (n : ℚ) / (2 * r + 1) * E ≤ ((q : ℚ) / 2) * E :=
    mul_le_mul_of_nonneg_right hdivlt.le hEnonneg
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hfactorle : R * (1 + (n : ℚ) / (2 * r + 1) * E) ≤
      R * (1 + ((q : ℚ) / 2) * E) := by
    exact mul_le_mul_of_nonneg_left (add_le_add_right hXle 1) hRnonneg
  have hFnonneg : 0 ≤ 1 + ((q : ℚ) / 2) * E := by positivity
  have hscaledR : R * (1 + ((q : ℚ) / 2) * E) ≤
      (1 / ((q : ℚ) ^ 2 + 3 * q + 3)) * (1 + ((q : ℚ) / 2) * E) :=
    mul_le_mul_of_nonneg_right hRle hFnonneg
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hcoeff : ((q : ℚ) / 2) * E =
      ((q : ℚ) + 1) ^ 2 / (2 * (q : ℚ) ^ 3) := by
    dsimp [E]
    field_simp [hqne]
  have htaueq :
      (1 / ((q : ℚ) ^ 2 + 3 * q + 3)) * (1 + ((q : ℚ) / 2) * E) + E = tau q := by
    rw [hcoeff]
    dsimp [tau, E]
    ring
  calc
    psiRatio G ≤ R * (1 + (n : ℚ) / (2 * r + 1) * E) + E := hrefined
    _ ≤ R * (1 + ((q : ℚ) / 2) * E) + E := add_le_add_left hfactorle E
    _ ≤ (1 / ((q : ℚ) ^ 2 + 3 * q + 3)) * (1 + ((q : ℚ) / 2) * E) + E :=
      add_le_add_left hscaledR E
    _ = tau q := htaueq

end PsiQ2
