import PsiQ2.GeneralQ.ThresholdEquality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The supersolvability threshold is attained (GT Brief 17, M8)

For a competing pair `(p, ℓ)` with `d = ord_ℓ(p)`, the additive group of the
field with `p ^ d` elements is acted on by its multiplicative elements of order
`ℓ`.  The semidirect product, times a cyclic group of order `q` when `q` is
neither `p` nor `ℓ`, is a threshold group whose order has smallest prime divisor
`q`.  Threshold groups are solvable and not supersolvable, so the bound of
`supersolvable_threshold` is attained for every prime `q ≥ 3`.
-/

namespace PsiQ2

universe u v

/-- A minimal normal subgroup of a supersolvable group is cyclic. -/
theorem IsSupersolvable.isCyclic_of_minimal {G : Type u} [Group G] (h : IsSupersolvable G)
    {P : Subgroup G} [hP : P.Normal] (hP0 : P ≠ ⊥)
    (hmin : ∀ W : Subgroup G, W ≤ P → W.Normal → W = ⊥ ∨ W = P) : IsCyclic P := by
  classical
  obtain ⟨n, H, h0, hn, hs⟩ := h
  have hex : ∃ i, P ⊓ H i ≠ ⊥ := ⟨n, by rwa [hn, inf_top_eq]⟩
  have hspec : P ⊓ H (Nat.find hex) ≠ ⊥ := Nat.find_spec hex
  have hle : Nat.find hex ≤ n := Nat.find_min' hex (by rwa [hn, inf_top_eq])
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hspec (by rw [h, h0, inf_bot_eq])
  have hjbot : P ⊓ H j = ⊥ := by
    by_contra hne
    exact Nat.find_min hex (by omega) hne
  rw [hj] at hspec hle
  obtain ⟨hHj, x, hx⟩ := hs j (by omega)
  have hnorm : (H (j + 1)).Normal := by
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact (hs (j + 1) hlt).1
    · rw [heq, hn]
      infer_instance
  have hPH : P ≤ H (j + 1) :=
    inf_eq_left.mp ((hmin _ inf_le_left inferInstance).resolve_left hspec)
  -- `P` embeds in the cyclic group `H (j + 1) / H j`
  have hmem : ∀ y : P, QuotientGroup.mk' (H j) y ∈
      Subgroup.zpowers (QuotientGroup.mk' (H j) x) := by
    intro y
    have hy := hPH y.2
    rw [hx] at hy
    obtain ⟨a, ha, w, hw, hyw⟩ := Subgroup.mem_sup_of_normal_left.mp hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    have ha1 : QuotientGroup.mk' (H j) a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [← hyw, map_mul, map_zpow, ha1, one_mul]
    exact Subgroup.zpow_mem_zpowers _ k
  let f : P →* Subgroup.zpowers (QuotientGroup.mk' (H j) x) :=
    ((QuotientGroup.mk' (H j)).comp P.subtype).codRestrict _ hmem
  refine isCyclic_of_injective f ((injective_iff_map_eq_one f).mpr fun y hy => ?_)
  have h1 : (y : G) ∈ H j := (QuotientGroup.eq_one_iff (y : G)).mp (congrArg Subtype.val hy)
  have h2 : (y : G) ∈ P ⊓ H j := ⟨y.2, h1⟩
  rw [hjbot, Subgroup.mem_bot] at h2
  exact Subtype.ext h2

/-- Threshold groups are not supersolvable. -/
theorem IsThresholdGroup.not_isSupersolvable {G : Type u} [Group G] [Finite G] {p ℓ : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hne : p ≠ ℓ) (hd : 2 ≤ orderOf (p : ZMod ℓ))
    (h : IsThresholdGroup p ℓ G) : ¬ IsSupersolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, K, hP, -, -, hcard, -, -, hexp, -, -, hidx⟩ := h
  obtain ⟨y, hy, hyC⟩ : ∃ y ∈ K, y ∉ Subgroup.centralizer (P : Set G) := by
    by_contra hcon
    push Not at hcon
    rw [Subgroup.relIndex_eq_one.mpr hcon] at hidx
    exact hℓ.one_lt.ne hidx
  have hfix : ∀ x ∈ P, x * y = y * x → x = 1 := fun x hx =>
    eq_one_of_commute_of_not_mem_centralizer hp hℓ hne hcard hidx hy hyC hx
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hcard
    exact (Nat.one_lt_pow (by omega) hp.one_lt).ne hcard
  have hmin : ∀ W : Subgroup G, W ≤ P → W.Normal → W = ⊥ ∨ W = P := by
    intro W hWP hW
    refine or_iff_not_imp_left.mpr fun hW0 => ?_
    obtain ⟨i, hi, hWc⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.card_dvd_of_le hWP)
    set a : MulAut W := MulAut.conjNormal y with ha
    have hcomm : ∀ w : W, a w = w → w = 1 := fun w hw => by
      have h1 := congrArg Subtype.val hw
      rw [ha, MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at h1
      exact Subtype.ext (hfix w (hWP w.2) h1.symm)
    have hord : orderOf a = ℓ := by
      refine orderOf_eq_prime ?_ fun h1 => hW0 ?_
      · have h1 := orderOf_conjNormal_eq hℓ hidx hy hyC
        have h2 := pow_orderOf_eq_one (MulAut.conjNormal y : MulAut P)
        rw [h1, ← map_pow] at h2
        rw [ha, ← map_pow]
        ext w
        have h3 := congrArg Subtype.val (DFunLike.congr_fun h2 ⟨w, hWP w.2⟩)
        rw [MulAut.conjNormal_apply] at h3 ⊢
        exact h3
      · rw [Subgroup.eq_bot_iff_forall]
        intro w hw
        exact congrArg Subtype.val (hcomm ⟨w, hw⟩ (by rw [h1]; rfl))
    have hmod := card_modEq_card_fixed hℓ hord
    have h1 : Nat.card {w : W // a w = w} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun u v => Subtype.ext ((hcomm u u.2).trans (hcomm v v.2).symm)⟩,
        ⟨⟨1, map_one a⟩⟩⟩
    rw [h1, hWc] at hmod
    have h2 : (p : ZMod ℓ) ^ i = 1 := by
      have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      push_cast at h3
      exact h3
    have h3 : i ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hWc
      exact hW0 (Subgroup.card_eq_one.mp hWc)
    have h4 : i = orderOf (p : ZMod ℓ) :=
      le_antisymm hi (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) (orderOf_dvd_of_pow_eq_one h2))
    exact Subgroup.eq_of_le_of_card_ge hWP (by rw [hWc, hcard, h4])
  intro hs
  have hcyc := hs.isCyclic_of_minimal hP0 hmin
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have h1 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (Subtype.ext (hexp x x.2))
  rw [hx, hcard] at h1
  have h2 := Nat.le_of_dvd hp.pos h1
  have h3 := Nat.pow_lt_pow_right hp.one_lt (show 1 < orderOf (p : ZMod ℓ) by omega)
  rw [pow_one] at h3
  omega

section Construction

variable {N : Type u} {K : Type v} [CommGroup N] [Group K] (φ : K →* MulAut N)

/-- A semidirect product with the right orders and action is a threshold group. -/
lemma isThresholdGroup_semidirectProduct [Finite N] [Finite K] [IsCyclic K] {p ℓ : ℕ}
    (hcard : Nat.card N = p ^ orderOf (p : ZMod ℓ)) (hcop : (Nat.card N).Coprime (Nat.card K))
    (hexp : ∀ x : N, x ^ p = 1) (hℓ : ℓ ∣ Nat.card K) (hℓ2 : ¬ ℓ ^ 2 ∣ Nat.card K)
    (hidx : φ.ker.index = ℓ) : IsThresholdGroup p ℓ (N ⋊[φ] K) := by
  have hN : Nat.card (SemidirectProduct.inl : N →* N ⋊[φ] K).range = Nat.card N :=
    (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv).symm
  have hK : Nat.card (SemidirectProduct.inr : K →* N ⋊[φ] K).range = Nat.card K :=
    (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv).symm
  have : Finite (N ⋊[φ] K) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨(SemidirectProduct.inl : N →* N ⋊[φ] K).range,
    (SemidirectProduct.inr : K →* N ⋊[φ] K).range, ?_, ?_, ?_, by rw [hN, hcard],
    by rwa [hN, hK], ?_, ?_, by rwa [hK], by rwa [hK], ?_⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · exact Subgroup.isComplement'_of_coprime (by rw [hN, hK, SemidirectProduct.card])
      (by rwa [hN, hK])
  · exact isCyclic_of_surjective _
      (SemidirectProduct.inr : K →* N ⋊[φ] K).rangeRestrict_surjective
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, hexp, map_one]
  · rw [← Subgroup.index_comap, ← hidx]
    congr 1
    ext k
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
    have key : ∀ x : N, ((SemidirectProduct.inl x : N ⋊[φ] K) * SemidirectProduct.inr k =
        SemidirectProduct.inr k * SemidirectProduct.inl x ↔ φ k x = x) := by
      intro x
      rw [← (SemidirectProduct.inl_injective (φ := φ)).eq_iff (a := φ k x) (b := x), SemidirectProduct.inl_aut,
        map_inv, mul_inv_eq_iff_eq_mul]
      exact eq_comm
    constructor
    · intro h
      ext x
      exact (key x).mp (h _ ⟨x, rfl⟩)
    · rintro h _ ⟨x, rfl⟩
      exact (key x).mpr (by rw [h]; rfl)

/-- Semidirect products of commutative groups by cyclic groups are solvable. -/
lemma isSolvable_semidirectProduct [IsCyclic K] : Group.IsSolvable (N ⋊[φ] K) := by
  let _ : CommGroup K := IsCyclic.commGroup
  exact Group.isSolvable_of_ker_le_range (SemidirectProduct.inl : N →* N ⋊[φ] K)
    SemidirectProduct.rightHom SemidirectProduct.range_inl_eq_ker_rightHom.ge

end Construction

/-- The units of a field act on its additive group by multiplication. -/
def unitsMulAut (F : Type u) [Field F] : Fˣ →* MulAut (Multiplicative F) where
  toFun a :=
    { toFun := fun x => Multiplicative.ofAdd ((a : F) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (((a⁻¹ : Fˣ) : F) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp [mul_assoc]

lemma unitsMulAut_injective (F : Type u) [Field F] : Function.Injective (unitsMulAut F) := by
  intro a b h
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : F)))
  simpa [unitsMulAut, Units.ext_iff] using h1

/-- **M8, the construction.** For a competing pair `(p, ℓ)` and `j` coprime to `pℓ`
there is a solvable threshold group of order `p ^ d * (ℓ * j)`. -/
theorem exists_isThresholdGroup {p ℓ j : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hne : p ≠ ℓ)
    (hj : j ≠ 0) (hpj : ¬ p ∣ j) (hℓj : ¬ ℓ ∣ j) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Group.IsSolvable G ∧
      Fintype.card G = p ^ orderOf (p : ZMod ℓ) * (ℓ * j) ∧ IsThresholdGroup p ℓ G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero j := ⟨hj⟩
  set d := orderOf (p : ZMod ℓ) with hd
  have hp0 : (p : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h).symm
  have hd0 : d ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨ℓ - 1, by have := hℓ.two_le; omega, ZMod.pow_card_sub_one_eq_one hp0⟩)).ne'
  let F := GaloisField p d
  have hF : Nat.card F = p ^ d := GaloisField.card p d hd0
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; exact (pow_pos hp.pos d).ne')
  have : Fintype F := Fintype.ofFinite F
  have hunits : ℓ ∣ Nat.card Fˣ := by
    rw [Nat.card_units, hF, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact (pow_orderOf_eq_one _).symm
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) ℓ hunits
  let A := Subgroup.zpowers a
  have hA : Nat.card A = ℓ := by rw [Nat.card_zpowers, ha]
  let J := Multiplicative (ZMod j)
  have hJ : Nat.card J = j := Nat.card_zmod j
  let K := A × J
  have hK : Nat.card K = ℓ * j := by rw [Nat.card_prod, hA, hJ]
  have hKc : IsCyclic K := Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by
    rw [hA, hJ]
    exact (Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓj⟩
  let φ : K →* MulAut (Multiplicative F) :=
    ((unitsMulAut F).comp A.subtype).comp (MonoidHom.fst A J)
  have hinj : Function.Injective ((unitsMulAut F).comp A.subtype) :=
    (unitsMulAut_injective F).comp A.subtype_injective
  have hker : φ.ker.index = ℓ := by
    have h1 : φ.ker = (MonoidHom.fst A J).ker := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact map_eq_one_iff _ hinj
    rw [h1, Subgroup.index_ker, MonoidHom.range_eq_top.mpr Prod.fst_surjective,
      Subgroup.card_top, hA]
  have hN : Nat.card (Multiplicative F) = p ^ d := hF
  have hcop : (Nat.card (Multiplicative F)).Coprime (Nat.card K) := by
    rw [hN, hK]
    refine Nat.Coprime.pow_left d ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_)
    rcases hp.dvd_mul.mp h with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h)
    · exact hpj h
  have hfin : Finite (Multiplicative F ⋊[φ] K) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let _ : Fintype (Multiplicative F ⋊[φ] K) := Fintype.ofFinite _
  refine ⟨Multiplicative F ⋊[φ] K, inferInstance, inferInstance,
    isSolvable_semidirectProduct φ, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, SemidirectProduct.card, hN, hK]
  · refine isThresholdGroup_semidirectProduct φ hN hcop (fun x => ?_) ⟨j, hK⟩ ?_ hker
    · have h1 : p • x.toAdd = 0 := by
        rw [nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul]
      exact h1
    · rw [hK, pow_two]
      exact fun h => hℓj (Nat.dvd_of_mul_dvd_mul_left hℓ.pos h)

/-- **M8, attained.** For every prime `q ≥ 3` the threshold is the value of `ψ′` at
a solvable, non-supersolvable group of odd order with smallest prime divisor `q`. -/
theorem exists_threshold_attained {q : ℕ} (hq : q.Prime) {c : ℚ} (h3 : 3 ≤ q)
    (hc : IsThresholdMax q c) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Group.IsSolvable G ∧
      ¬ 2 ∣ Fintype.card G ∧ (Fintype.card G).minFac = q ∧
      ¬ IsSupersolvable G ∧ psiRatio G = c := by
  obtain ⟨p, ℓ, ⟨hp, hℓ, hqp, hqℓ, hne, hd⟩, hval⟩ := hc.1
  obtain ⟨j, hj0, hpj, hℓj, hj1, hqj⟩ : ∃ j, j ≠ 0 ∧ ¬ p ∣ j ∧ ¬ ℓ ∣ j ∧ j ∣ q ∧
      (q = p ∨ q = ℓ ∨ q = j) := by
    by_cases h : q = p ∨ q = ℓ
    · exact ⟨1, one_ne_zero, hp.one_lt.ne' ∘ Nat.dvd_one.mp, hℓ.one_lt.ne' ∘ Nat.dvd_one.mp,
        one_dvd q, by tauto⟩
    · push Not at h
      exact ⟨q, hq.ne_zero, fun h1 => h.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1).symm,
        fun h1 => h.2 ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp h1).symm, dvd_rfl, Or.inr (Or.inr rfl)⟩
  obtain ⟨G, _, _, hsol, hcard, hG⟩ := exists_isThresholdGroup hp hℓ hne hj0 hpj hℓj
  have hge : ∀ r : ℕ, r.Prime → r ∣ Fintype.card G → q ≤ r := by
    intro r hr h
    rw [hcard] at h
    rcases hr.dvd_mul.mp h with h | h
    · exact hqp.trans_eq ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)).symm
    · rcases hr.dvd_mul.mp h with h | h
      · exact hqℓ.trans_eq ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp h).symm
      · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp (h.trans hj1)).symm.le
  have hqd : q ∣ Fintype.card G := by
    rw [hcard]
    rcases hqj with h | h | h
    · rw [h]
      exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    · rw [h]
      exact Dvd.dvd.mul_left (dvd_mul_right ℓ j) _
    · rw [h]
      exact Dvd.dvd.mul_left (dvd_mul_left j ℓ) _
  have hcard1 : Fintype.card G ≠ 1 := fun h => hq.one_lt.ne' (Nat.dvd_one.mp (h ▸ hqd))
  refine ⟨G, inferInstance, inferInstance, hsol, fun h => ?_, ?_,
    hG.not_isSupersolvable hp hℓ hne hd, ?_⟩
  · have := hge 2 Nat.prime_two h
    omega
  · exact le_antisymm (Nat.minFac_le_of_dvd hq.two_le hqd)
      (hge _ (Nat.minFac_prime hcard1) (Nat.minFac_dvd _))
  · rw [hG.psiRatio_eq hp hℓ hne, hval]

end PsiQ2
