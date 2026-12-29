import PsiQ2.Quandle.Faithful

open Equiv Finset
open scoped commutatorElement

namespace PsiQ2.Quandle

/-! ## a minimal normal subgroup is a product of simple groups permuted by `z` -/

structure PowerStruct (G : Type) [Group G] (N : Subgroup G) (z : G) : Prop where
  out : ∃ (L : Subgroup G) (k : ℕ) (tau : MulAut L) (φ : (Fin (k+2) → L) →* G),
    IsSimpleGroup L ∧ (∃ a b : L, a * b ≠ b * a) ∧ Function.Injective φ ∧ φ.range = N ∧
    ∀ n, z * φ n * z⁻¹ = φ (sigma tau n)

lemma minimal_normal_structure {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (z : G) (hnc : ∃ a ∈ N, ∃ b ∈ N, a * b ≠ b * a)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M)
    (hgen : ∀ g : G, ∃ n ∈ N, ∃ k : ℕ, g = n * z ^ k) :
    IsSimpleGroup N ∨ PowerStruct G N z := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  have hNne : N ≠ ⊥ := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := hnc
    rw [h, Subgroup.mem_bot] at ha
    subst ha; simp at hab
  -- subgroups of `N` normalized by `N`
  let NN : Subgroup G → Prop := fun M => M ≤ N ∧ ∀ n ∈ N, ∀ m ∈ M, n * m * n⁻¹ ∈ M
  let S : Set (Subgroup G) := {M | NN M ∧ M ≠ ⊥}
  have hS : S.Nonempty := ⟨N, ⟨le_rfl, fun n hn m hm => mul_mem (mul_mem hn hm) (inv_mem hn)⟩, hNne⟩
  have hSf := Set.toFinite S
  obtain ⟨L0, hL0S, hL0min'⟩ := hSf.toFinset.exists_min_image (fun M : Subgroup G => Nat.card M)
    (by simpa using hS)
  have hL0S' : L0 ∈ S := hSf.mem_toFinset.1 hL0S
  obtain ⟨hL0, hL0ne⟩ := hL0S'
  have hL0min : ∀ M ∈ S, Nat.card L0 ≤ Nat.card M := fun M hM => hL0min' M (hSf.mem_toFinset.2 hM)
  let c : ℕ → G →* G := fun i => (MulAut.conj (z ^ i)).toMonoidHom
  have c_apply : ∀ i x, c i x = z ^ i * x * (z ^ i)⁻¹ := fun _ _ => rfl
  have c_inj : ∀ i, Function.Injective (c i) := fun i => (MulAut.conj (z ^ i)).injective
  have c_add : ∀ i j x, c (i + j) x = c i (c j x) := by
    intro i j x
    simp only [c_apply, pow_add]; group
  let Li : ℕ → Subgroup G := fun i => L0.map (c i)
  have Li_add : ∀ i j, Li (i + j) = (Li j).map (c i) := by
    intro i j
    simp only [Li, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext (c_add i j)
  have Li0 : Li 0 = L0 := by
    have : c 0 = MonoidHom.id G := by ext x; simp [c_apply]
    simp only [Li, this, Subgroup.map_id]
  have cN : ∀ (g : G), ∀ n ∈ N, g * n * g⁻¹ ∈ N := fun g n hn =>
    (inferInstance : N.Normal).conj_mem n hn g
  have Li_NN : ∀ i, NN (Li i) := by
    intro i
    constructor
    · rintro x ⟨y, hy, rfl⟩
      exact cN _ _ (hL0.1 hy)
    · rintro n hn x ⟨y, hy, rfl⟩
      have hn' : (z ^ i)⁻¹ * n * (z ^ i)⁻¹⁻¹ ∈ N := cN _ _ hn
      refine ⟨_, hL0.2 _ hn' y hy, ?_⟩
      simp only [c_apply]; group
  have Li_card : ∀ i, Nat.card (Li i) = Nat.card L0 := fun i =>
    (Nat.card_congr (Subgroup.equivMapOfInjective L0 (c i) (c_inj i)).toEquiv).symm
  have Li_ne : ∀ i, Li i ≠ ⊥ := by
    intro i h
    apply hL0ne
    exact (Subgroup.map_eq_bot_iff_of_injective L0 (c_inj i)).1 h
  -- two of them are equal or commute
  have minimal : ∀ i (M : Subgroup G), NN M → M ≠ ⊥ → M ≤ Li i → M = Li i := by
    intro i M hM hne hle
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Li_card]; exact hL0min M ⟨hM, hne⟩
  have dich : ∀ i j, Li i = Li j ∨ ∀ a ∈ Li i, ∀ b ∈ Li j, Commute a b := by
    intro i j
    have hI : NN (Li i ⊓ Li j) := ⟨inf_le_left.trans (Li_NN i).1, fun n hn m hm =>
      ⟨(Li_NN i).2 n hn m hm.1, (Li_NN j).2 n hn m hm.2⟩⟩
    by_cases h : Li i ⊓ Li j = ⊥
    · right
      intro a ha b hb
      have h1 : a * b * a⁻¹ * b⁻¹ ∈ Li i ⊓ Li j := by
        refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
        · have := (Li_NN i).2 b ((Li_NN j).1 hb) _ (inv_mem ha)
          have := mul_mem ha this
          simpa only [mul_assoc] using this
        · exact mul_mem ((Li_NN j).2 a ((Li_NN i).1 ha) b hb) (inv_mem hb)
      rw [h, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
    · left
      have h1 := minimal i _ hI h inf_le_left
      have h2 := minimal j _ hI h inf_le_right
      exact h1.symm.trans h2
  -- the period
  have hper : ∃ t, 0 < t ∧ Li t = L0 := by
    refine ⟨orderOf z, orderOf_pos z, ?_⟩
    have : c (orderOf z) = MonoidHom.id G := by
      ext x; simp [c_apply, pow_orderOf_eq_one]
    simp only [Li, this, Subgroup.map_id]
  set t := Nat.find hper with ht
  obtain ⟨ht0, htL⟩ : 0 < t ∧ Li t = L0 := Nat.find_spec hper
  have distinct : ∀ i j, i < j → j < t → Li i ≠ Li j := by
    intro i j hij hjt h
    have h1 : Li (j - i) = L0 := by
      have e1 : Li j = (Li (j - i)).map (c i) := by
        rw [← Li_add]; congr 1; omega
      have e2 : Li i = L0.map (c i) := rfl
      exact (Subgroup.map_injective (c_inj i) (e2.symm.trans (h.trans e1))).symm
    exact Nat.find_min hper (show j - i < Nat.find hper by omega) ⟨by omega, h1⟩
  have comm : Pairwise fun i j : Fin t => ∀ x y : L0,
      Commute (((c i).comp L0.subtype) x) (((c j).comp L0.subtype) y) := by
    intro i j hij x y
    have hne : Li i ≠ Li j := by
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · exact distinct _ _ h j.2
      · exact (distinct _ _ h i.2).symm
    exact ((dich i j).resolve_left hne) _ ⟨x.1, x.2, rfl⟩ _ ⟨y.1, y.2, rfl⟩
  let φ : (Fin t → L0) →* G := MonoidHom.noncommPiCoprod (fun i => (c i).comp L0.subtype) comm
  have φ_single : ∀ (i : Fin t) (x : L0), φ (Pi.mulSingle i x) = c i x.1 := fun i x =>
    MonoidHom.noncommPiCoprod_mulSingle _ _ _
  have hrange : φ.range = ⨆ i : Fin t, Li i := by
    rw [MonoidHom.noncommPiCoprod_range]
    congr 1
    funext i
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hrange_le : φ.range ≤ N := by
    rw [hrange]
    exact iSup_le fun i => (Li_NN i).1
  have hle_range : ∀ i : Fin t, Li i ≤ φ.range := fun i => by
    rw [hrange]; exact le_iSup (fun i : Fin t => Li i) i
  have hnormal : φ.range.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
    intro g _
    obtain ⟨n, hn, k, rfl⟩ := hgen g
    have maps : ∀ h : G, (∀ i : Fin t, (Li i).map (MulAut.conj h).toMonoidHom ≤ φ.range) →
        h ∈ Subgroup.normalizer (φ.range : Set G) := by
      intro h hh
      have hle : φ.range.map (MulAut.conj h).toMonoidHom ≤ φ.range := by
        conv_lhs => rw [hrange]
        rw [Subgroup.map_iSup]
        exact iSup_le hh
      have heq : φ.range.map (MulAut.conj h).toMonoidHom = φ.range := by
        apply Subgroup.eq_of_le_of_card_ge hle
        exact (Nat.card_congr (Subgroup.equivMapOfInjective φ.range _
          (MulAut.conj h).injective).toEquiv).le
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx; exact hle ⟨x, hx, rfl⟩
      · intro hx
        change h * x * h⁻¹ ∈ φ.range at hx
        rw [← heq] at hx
        obtain ⟨y, hy, e⟩ := hx
        have : y = x := (MulAut.conj h).injective e
        rwa [this] at hy
    refine mul_mem (maps n fun i => ?_) (pow_mem (maps z fun i => ?_) k)
    · rintro x ⟨y, hy, rfl⟩
      exact hle_range i ((Li_NN i).2 n hn y hy)
    · have e : (Li i).map (MulAut.conj z).toMonoidHom = Li (1 + i) := by
        rw [Li_add]
        congr 1
        ext x; simp [c_apply]
      rw [e]
      by_cases h : 1 + (i : ℕ) < t
      · exact hle_range ⟨_, h⟩
      · have : 1 + (i : ℕ) = t := by have := i.2; omega
        have e2 : Li (1 + i) = Li 0 := ((congrArg Li this).trans htL).trans Li0.symm
        exact e2.le.trans (hle_range ⟨0, ht0⟩)
  have hrange_eq : φ.range = N := by
    refine le_antisymm hrange_le (hmin _ hnormal fun h => ?_)
    have := hle_range ⟨0, ht0⟩
    rw [h, le_bot_iff] at this
    exact Li_ne _ this
  -- `L0` is noncommutative with trivial centre
  have L0nc : ∃ a b : L0, a * b ≠ b * a := by
    by_contra h
    push Not at h
    have hi : ∀ i, ∀ a ∈ Li i, ∀ b ∈ Li i, a * b = b * a := by
      rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have := congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)
      simp only [Subgroup.coe_mul] at this
      rw [← map_mul, ← map_mul, this]
    have hall : ∀ u v : Fin t → L0, u * v = v * u := fun u v => funext fun i => h _ _
    obtain ⟨a, ha, b, hb, hab⟩ := hnc
    rw [← hrange_eq] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact hab (by rw [← map_mul, ← map_mul, hall])
  have centre : ∀ x : L0, (∀ y : L0, x * y = y * x) → x = 1 := by
    let Zc : Subgroup G := L0 ⊓ Subgroup.centralizer (L0 : Set G)
    have hZ : NN Zc := by
      refine ⟨inf_le_left.trans hL0.1, fun n hn m hm => Subgroup.mem_inf.2 ⟨hL0.2 n hn m hm.1, ?_⟩⟩
      refine Subgroup.mem_centralizer_iff.2 ?_
      intro y hy
      have hy' : n⁻¹ * y * n⁻¹⁻¹ ∈ L0 := hL0.2 _ (inv_mem hn) y hy
      have := Subgroup.mem_centralizer_iff.1 hm.2 _ hy'
      calc y * (n * m * n⁻¹) = n * ((n⁻¹ * y * n⁻¹⁻¹) * m) * n⁻¹ := by group
        _ = n * (m * (n⁻¹ * y * n⁻¹⁻¹)) * n⁻¹ := by rw [this]
        _ = n * m * n⁻¹ * y := by group
    have hZbot : Zc = ⊥ := by
      by_contra hne
      have h1 : Zc = L0 := by
        have := minimal 0 Zc hZ hne (by rw [Li0]; exact inf_le_left)
        rwa [Li0] at this
      obtain ⟨a, b, hab⟩ := L0nc
      apply hab
      have ha : (a : G) ∈ Zc := h1.symm ▸ a.2
      exact Subtype.ext (Subgroup.mem_centralizer_iff.1 ha.2 b b.2).symm
    intro x hx
    have : (x : G) ∈ Zc := ⟨x.2, Subgroup.mem_centralizer_iff.2 fun y hy =>
      (congrArg Subtype.val (hx ⟨y, hy⟩)).symm⟩
    rw [hZbot, Subgroup.mem_bot] at this
    exact Subtype.ext this
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro n hn
    funext i
    apply centre
    intro y
    have h1 : φ (n * Pi.mulSingle i y * n⁻¹) = φ (Pi.mulSingle i y) := by
      rw [map_mul, map_mul, map_inv, hn]; simp
    have h2 : n * Pi.mulSingle i y * n⁻¹ = Pi.mulSingle i (n i * y * (n i)⁻¹) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [h2, φ_single, φ_single] at h1
    have h3 := Subtype.ext (c_inj _ h1)
    calc n i * y = (n i * y * (n i)⁻¹) * n i := by group
      _ = y * n i := by rw [h3]
  have hsimpleL : IsSimpleGroup L0 := by
    have : Nontrivial L0 := (Subgroup.nontrivial_iff_ne_bot _).2 hL0ne
    refine ⟨fun M hM => ?_⟩
    let M' := M.map L0.subtype
    have hM' : NN M' := by
      refine ⟨(Subgroup.map_subtype_le M).trans hL0.1, ?_⟩
      rintro n hn _ ⟨x, hx, rfl⟩
      rw [← hrange_eq] at hn
      obtain ⟨m, rfl⟩ := hn
      let i0 : Fin t := ⟨0, ht0⟩
      have hx0 : φ (Pi.mulSingle i0 x) = x.1 := by
        rw [φ_single]; simp [c_apply, i0]
      have h2 : m * Pi.mulSingle i0 x * m⁻¹ = Pi.mulSingle i0 (m i0 * x * (m i0)⁻¹) := by
        funext j
        by_cases h : j = i0
        · subst h; simp
        · simp [h]
      refine ⟨_, hM.conj_mem x hx (m i0), ?_⟩
      change ((m i0 * x * (m i0)⁻¹ : L0) : G) = φ m * L0.subtype x * (φ m)⁻¹
      rw [Subgroup.subtype_apply, ← hx0, ← map_inv, ← map_mul, ← map_mul, h2, φ_single]
      simp [c_apply, i0]
    by_cases h : M' = ⊥
    · left
      exact (Subgroup.map_eq_bot_iff_of_injective M L0.subtype_injective).1 h
    · right
      have h1 : M' = L0 := by
        have := minimal 0 M' hM' h (by rw [Li0]; exact Subgroup.map_subtype_le M)
        rwa [Li0] at this
      rw [eq_top_iff]
      intro x _
      have : (x : G) ∈ M' := h1.symm ▸ x.2
      obtain ⟨y, hy, e⟩ := this
      rwa [Subtype.ext e] at hy
  rcases Nat.lt_or_ge t 2 with h1 | h2
  · left
    have htone : t = 1 := by omega
    have : N = L0 := by
      rw [← hrange_eq, hrange]
      apply le_antisymm
      · refine iSup_le fun i => ?_
        have : (i : ℕ) = 0 := by have := i.2; omega
        rw [this, Li0]
      · exact Li0.symm.le.trans (le_iSup (fun i : Fin t => Li i) ⟨0, ht0⟩)
    rw [this]; exact hsimpleL
  · right
    obtain ⟨k, hk⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    have hmapt : L0.map (MulAut.conj (z ^ t)).toMonoidHom = L0 := htL
    let tau : MulAut L0 := ((MulAut.conj (z ^ t)).subgroupMap L0).trans (MulEquiv.subgroupCongr hmapt)
    have tau_apply : ∀ x : L0, (tau x : G) = c t x.1 := fun _ => rfl
    -- transport along `t = k + 2`
    have key : ∀ (m : ℕ) (hm : t = m) (ψ : (Fin m → L0) →* G),
        (∀ (i : Fin m) x, ψ (Pi.mulSingle i x) = c i x.1) → m = k + 2 →
        Function.Injective ψ → ψ.range = N → PowerStruct G N z := by
      intro m hm ψ hψ hm2 hi hr
      subst hm2
      refine ⟨L0, k, tau, ψ, hsimpleL, L0nc, hi, hr, ?_⟩
      have hom : (MulAut.conj z).toMonoidHom.comp ψ = ψ.comp (sigma tau).toMonoidHom := by
        have key : Subgroup.pi Set.univ (fun _ : Fin (k+2) => (⊤ : Subgroup L0)) ≤
            MonoidHom.eqLocus ((MulAut.conj z).toMonoidHom.comp ψ) (ψ.comp (sigma tau).toMonoidHom) := by
          rw [Subgroup.pi_le_iff]
          intro i
          rintro _ ⟨x, -, rfl⟩
          revert x
          intro x
          change z * ψ (Pi.mulSingle i x) * z⁻¹ = ψ (sigma tau (Pi.mulSingle i x))
          have hz : z * ψ (Pi.mulSingle i x) * z⁻¹ = c (1 + i) x.1 := by
            rw [hψ, c_add]; simp [c_apply]
          rw [hz]
          induction i using Fin.lastCases with
          | last =>
            have hs : sigma tau (Pi.mulSingle (Fin.last (k+1)) x) = Pi.mulSingle 0 (tau x) := by
              funext j
              induction j using Fin.cases with
              | zero => simp
              | succ j => simp [Fin.succ_ne_zero, (Fin.castSucc_lt_last j).ne]
            rw [hs, hψ, tau_apply, Fin.val_zero, Fin.val_last]
            have e : 1 + (k + 1) = t := by omega
            rw [e]
            simp [c_apply]
          | cast i =>
            have hs : sigma tau (Pi.mulSingle i.castSucc x) = Pi.mulSingle i.succ x := by
              funext j
              induction j using Fin.cases with
              | zero =>
                simp [(Fin.succ_ne_zero i).symm, (Fin.castSucc_lt_last i).ne']
              | succ j =>
                rw [sigma_succ]
                by_cases h : j = i
                · subst h; simp
                · rw [Pi.mulSingle_eq_of_ne (by simpa using h), Pi.mulSingle_eq_of_ne (by simpa using h)]
            rw [hs, hψ, Fin.val_succ, Fin.val_castSucc, Nat.add_comm]
        exact MonoidHom.ext fun n => key (Subgroup.mem_pi _ |>.2 fun _ _ => Subgroup.mem_top _)
      intro n
      exact DFunLike.congr_fun hom n
    exact key t rfl φ φ_single hk hinj hrange_eq

end PsiQ2.Quandle
