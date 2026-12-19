import PsiQ2.General.NonNormalSylow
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

end PsiQ2
