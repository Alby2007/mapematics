import PsiQ2.Fitting.SolvableCoset
import PsiQ2.Fitting.SmallAction
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# `S₄` as a quotient (GT Brief 20)

`exists_surjective_perm_four`: a finite solvable group that is not metanilpotent and has a
cyclic subgroup of index at most 14 has a quotient isomorphic to `S₄`. Unconditional.
-/

namespace PsiQ2

open Subgroup

universe u

namespace Fitting

lemma isNilpotent_quotient_ker {G H : Type*} [Group G] [Group H] (f : G →* H)
    (h : Group.IsNilpotent H) {K : Subgroup G} [K.Normal] (hK : f.ker = K) :
    Group.IsNilpotent (G ⧸ K) := by
  have : Group.IsNilpotent (G ⧸ f.ker) :=
    Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.kerLift f)
      (by rw [(MonoidHom.ker_eq_bot_iff _).2 (QuotientGroup.kerLift_injective f)]; exact bot_le)
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hK)

/-- A group that embeds in a product of two metanilpotent groups is metanilpotent. -/
lemma metanilpotent_of_ker_inf {G A B : Type*} [Group G] [Group A] [Group B] (f : G →* A)
    (g : G →* B) (h : f.ker ⊓ g.ker = ⊥) (hA : Metanilpotent A) (hB : Metanilpotent B) :
    Metanilpotent G := by
  obtain ⟨N, hNn, hN, hN'⟩ := hA
  obtain ⟨K, hKn, hK, hK'⟩ := hB
  let ψ : G →* (A ⧸ N) × (B ⧸ K) :=
    ((QuotientGroup.mk' N).comp f).prod ((QuotientGroup.mk' K).comp g)
  have h1 : ∀ x : ψ.ker, f x ∈ N := fun x =>
    (QuotientGroup.eq_one_iff _).1 (congrArg Prod.fst (MonoidHom.mem_ker.1 x.2))
  have h2 : ∀ x : ψ.ker, g x ∈ K := fun x =>
    (QuotientGroup.eq_one_iff _).1 (congrArg Prod.snd (MonoidHom.mem_ker.1 x.2))
  refine ⟨ψ.ker, inferInstance, ?_, isNilpotent_quotient_ker ψ inferInstance rfl⟩
  let j : ψ.ker →* N × K :=
    ((f.comp ψ.ker.subtype).codRestrict N h1).prod ((g.comp ψ.ker.subtype).codRestrict K h2)
  refine Subgroup.isNilpotent_of_ker_le_center j fun x hx => ?_
  have hx1 : f x = 1 := congrArg (fun q : N × K => (q.1 : A)) (MonoidHom.mem_ker.1 hx)
  have hx2 : g x = 1 := congrArg (fun q : N × K => (q.2 : B)) (MonoidHom.mem_ker.1 hx)
  have : (x : G) ∈ f.ker ⊓ g.ker := ⟨hx1, hx2⟩
  rw [h, mem_bot] at this
  rw [show x = 1 from Subtype.ext this]
  exact one_mem _

/-- If `X ⧸ V` is metanilpotent and `X` is not, some maximal subgroup does not contain `V`. -/
lemma exists_isCoatom_not_le {X : Type*} [Group X] [Finite X] (V : Subgroup X) [V.Normal]
    (hV : Metanilpotent (X ⧸ V)) (hn : ¬ Metanilpotent X) :
    ∃ M : Subgroup X, IsCoatom M ∧ ¬ V ≤ M := by
  by_contra hcon
  have hall : ∀ M : Subgroup X, IsCoatom M → V ≤ M := fun M hM => by
    by_contra h; exact hcon ⟨M, hM, h⟩
  obtain ⟨N, hNn, hN, hQ⟩ := hV
  let π := QuotientGroup.mk' V
  let A : Subgroup X := N.comap π
  have hAn : A.Normal := hNn.comap π
  refine hn ⟨A, hAn, ?_, isNilpotent_quotient_ker ((QuotientGroup.mk' N).comp π) hQ ?_⟩
  swap
  · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  refine ((Group.isNilpotent_of_finite_tfae (G := A)).out 1 4).2 fun q hq P => ?_
  have hqf : Fact q.Prime := hq
  let πA : A →* N := (π.comp A.subtype).codRestrict N fun a => a.2
  have hπA : Function.Surjective πA := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V y
    exact ⟨⟨x, hy⟩, rfl⟩
  let Q : Sylow q N := P.mapSurjective hπA
  have hQn : (Q : Subgroup N).Normal := inferInstance
  have hQc : (Q : Subgroup N).Characteristic := Sylow.characteristic_of_normal Q hQn
  let Qx : Subgroup (X ⧸ V) := (Q : Subgroup N).map N.subtype
  have hQx : Qx.Normal := ConjAct.normal_of_characteristic_of_normal
  let W : Subgroup X := Qx.comap π
  have hWn : W.Normal := hQx.comap π
  let P' : Subgroup X := (P : Subgroup A).map A.subtype
  have hP'W : P' ≤ W := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨πA a, ⟨a, ha, rfl⟩, rfl⟩
  have hWP : W ≤ P' ⊔ V := by
    rintro w ⟨n, ⟨a, ha, rfl⟩, hw⟩
    have h1 : (a : X)⁻¹ * w ∈ V := QuotientGroup.eq.1 hw
    rw [show w = (a : X) * ((a : X)⁻¹ * w) by group]
    exact mul_mem_sup ⟨a, ha, rfl⟩ h1
  have hWA : W ≤ A := by
    rintro w ⟨n, -, hw⟩
    change π w ∈ N
    rw [← hw]; exact n.2
  have hP'A : P'.subgroupOf A = P := comap_map_eq_self_of_injective A.subtype_injective _
  have hidx : ¬ q ∣ (P'.subgroupOf W).index := by
    intro hd
    refine P.not_dvd_index ?_
    rw [← hP'A]
    change q ∣ P'.relIndex A
    rw [← relIndex_mul_relIndex P' W A hP'W hWA]
    exact dvd_mul_of_dvd_left hd _
  have hP'p : IsPGroup q P' := P.isPGroup.map _
  let T : Sylow q W := (hP'p.comap_subtype (K := W)).toSylow hidx
  have hF := Sylow.normalizer_sup_eq_top T
  have hT : (T : Subgroup W).map W.subtype = P' := by
    change (P'.subgroupOf W).map W.subtype = P'
    rw [subgroupOf_map_subtype, inf_of_le_left hP'W]
  rw [hT] at hF
  have hnorm : normalizer (P' : Set X) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
    refine hM.1 (top_le_iff.1 (hF ▸ sup_le hle (hWP.trans (sup_le ?_ (hall M hM)))))
    exact le_normalizer.trans hle
  have hP'n : P'.Normal := normalizer_eq_top_iff.1 hnorm
  rw [← hP'A]
  exact hP'n.comap A.subtype

lemma le_normalizer_of_conj_mem {X : Type*} [Group X] {H W : Subgroup X}
    (h : ∀ g ∈ H, ∀ w ∈ W, g * w * g⁻¹ ∈ W) : H ≤ normalizer (W : Set X) := by
  intro g hg
  rw [mem_normalizer_iff]
  refine fun w => ⟨fun hw => h g hg w hw, fun hw => ?_⟩
  have := h g⁻¹ (H.inv_mem hg) _ hw
  simpa [mul_assoc] using this

/-- Proposition B when every proper quotient is metanilpotent. -/
lemma exists_surjective_of_minimal {X : Type*} [Group X] [Finite X] (hsol : Group.IsSolvable X)
    (C : Subgroup X) [IsCyclic C] (hC : C.index ≤ 14) (hn : ¬ Metanilpotent X)
    (hq : ∀ N : Subgroup X, ∀ _ : N.Normal, N ≠ ⊥ → Metanilpotent (X ⧸ N)) :
    ∃ f : X →* Equiv.Perm (Fin 4), Function.Surjective f := by
  classical
  have hnilX : ¬ Group.IsNilpotent X := fun h =>
    hn ⟨⊤, inferInstance, inferInstance, inferInstance⟩
  have hnt : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnilX inferInstance
  -- a minimal normal subgroup
  have hex : ∃ m, ∃ N : Subgroup X, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = m :=
    ⟨_, ⊤, inferInstance, top_ne_bot, rfl⟩
  obtain ⟨V, hVn, hVb, hVcard⟩ := Nat.find_spec hex
  have hmin : ∀ W : Subgroup X, W ≤ V → W.Normal → W = ⊥ ∨ W = V := by
    intro W hW hWn
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      refine Subgroup.eq_of_le_of_card_ge hW ?_
      rw [hVcard]
      exact Nat.find_min' hex ⟨W, hWn, hb, rfl⟩
  clear hVcard
  obtain ⟨p, N, hp, hNn, hNV, hpow⟩ := exists_normal_lt_pow_mem V inferInstance hVb
  have hNb : N = ⊥ := (hmin N hNV.le hNn).resolve_right hNV.ne
  have hexp : ∀ v : V, v ^ p = 1 := fun v => Subtype.ext (by
    have := hpow v v.2
    rwa [hNb, mem_bot] at this)
  have hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by
    have hlt : ⁅V, V⁆ < V := Group.IsSolvable.commutator_lt_of_ne_bot hVb
    have hVV : ⁅V, V⁆ = ⊥ := (hmin _ hlt.le (commutator_normal V V)).resolve_right hlt.ne
    intro x hx y hy
    have h2 := commutator_mem_commutator hx hy
    rwa [hVV, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
  let _ : CommGroup V :=
    { (inferInstance : Group V) with mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.card V = p ^ k :=
    IsPGroup.iff_card.1 fun v => ⟨1, by rw [pow_one]; exact hexp v⟩
  -- a complement
  obtain ⟨M, hM, hVM⟩ := exists_isCoatom_not_le V (hq V hVn hVb) hn
  have hsup : V ⊔ M = ⊤ := hM.2 _ (right_lt_sup.2 hVM)
  have hnormal : ∀ W : Subgroup X, (∀ g ∈ V, ∀ w ∈ W, g * w * g⁻¹ ∈ W) →
      (∀ g ∈ M, ∀ w ∈ W, g * w * g⁻¹ ∈ W) → W.Normal := fun W h1 h2 =>
    normalizer_eq_top_iff.1 (top_le_iff.1 (hsup ▸ sup_le (le_normalizer_of_conj_mem h1)
      (le_normalizer_of_conj_mem h2)))
  have hinf : V ⊓ M = ⊥ := by
    refine (hmin _ inf_le_left (hnormal _ ?_ ?_)).resolve_right fun h => hVM (inf_eq_left.1 h)
    · rintro g hg w ⟨hw1, hw2⟩
      rw [hcomm g hg w hw1, mul_inv_cancel_right]
      exact ⟨hw1, hw2⟩
    · rintro g hg w ⟨hw1, hw2⟩
      exact ⟨hVn.conj_mem w hw1 g, M.mul_mem (M.mul_mem hg hw2) (M.inv_mem hg)⟩
  have hD : M ⊓ centralizer (V : Set X) = ⊥ := by
    by_contra hb
    have hDn : (M ⊓ centralizer (V : Set X)).Normal := by
      refine hnormal _ ?_ ?_
      · rintro g hg w ⟨hw1, hw2⟩
        rw [mem_centralizer_iff.1 hw2 g hg, mul_inv_cancel_right]
        exact ⟨hw1, hw2⟩
      · rintro g hg w ⟨hw1, hw2⟩
        have hcn : (centralizer (V : Set X)).Normal := inferInstance
        exact ⟨M.mul_mem (M.mul_mem hg hw1) (M.inv_mem hg), hcn.conj_mem w hw2 g⟩
    refine hn (metanilpotent_of_ker_inf (QuotientGroup.mk' (M ⊓ centralizer (V : Set X)))
      (QuotientGroup.mk' V) ?_ (hq _ hDn hb) (hq V hVn hVb))
    rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk', eq_bot_iff, ← hinf]
    exact fun x hx => ⟨hx.2, hx.1.1⟩
  -- the action on `V`
  let α : X →* MulAut V := MulAut.conjNormal
  have hα : ∀ (g : X) (v : V), ((α g v : V) : X) = g * v * g⁻¹ := fun g v =>
    MulAut.conjNormal_apply g v
  have hker : α.ker = V := by
    ext x
    have hiff : x ∈ α.ker ↔ x ∈ centralizer (V : Set X) := by
      rw [MonoidHom.mem_ker, mem_centralizer_iff]
      constructor
      · intro h v hv
        have h1 := hα x ⟨v, hv⟩
        rw [h, MulAut.one_apply] at h1
        exact (eq_mul_inv_iff_mul_eq.1 h1)
      · intro h
        refine MulEquiv.ext fun v => Subtype.ext ?_
        rw [hα, MulAut.one_apply, ← h v v.2, mul_inv_cancel_right]
    rw [hiff]
    constructor
    · intro hx
      have hx' : x ∈ V ⊔ M := hsup ▸ mem_top x
      rw [← SetLike.mem_coe, normal_mul] at hx'
      obtain ⟨v, hv, m, hm, rfl⟩ := hx'
      have hvc : v ∈ centralizer (V : Set X) :=
        mem_centralizer_iff.2 fun y hy => hcomm y hy v hv
      have hmD : m ∈ M ⊓ centralizer (V : Set X) := ⟨hm, by
        have := mul_mem (inv_mem hvc) hx
        rwa [inv_mul_cancel_left] at this⟩
      rw [hD, mem_bot] at hmD
      simpa [hmD] using hv
    · exact fun hx => mem_centralizer_iff.2 fun y hy => hcomm y hy x hx
  have hirr : ∀ W : Subgroup V, (∀ a ∈ α.range, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    have hWn : (W.map V.subtype).Normal := by
      refine ⟨?_⟩
      rintro _ ⟨w, hw, rfl⟩ g
      exact ⟨α g w, hW _ ⟨g, rfl⟩ w hw, hα g w⟩
    rcases hmin _ (map_subtype_le W) hWn with h | h
    · exact Or.inl ((map_eq_bot_iff_of_injective _ V.subtype_injective).1 h)
    · right
      refine top_le_iff.1 fun v _ => ?_
      have : (v : X) ∈ W.map V.subtype := h.symm ▸ v.2
      obtain ⟨w, hw, hwv⟩ := this
      rwa [← show w = v from Subtype.ext hwv]
  have hnil : ¬ Group.IsNilpotent α.range := fun h =>
    hn ⟨V, hVn, CommGroup.isNilpotent, isNilpotent_quotient_ker α.rangeRestrict h
      (by rw [MonoidHom.ker_rangeRestrict, hker])⟩
  let B : Subgroup α.range := C.map α.rangeRestrict
  have hBc : IsCyclic B := isCyclic_of_surjective _ (α.rangeRestrict.subgroupMap_surjective C)
  -- counting
  have hXR : Nat.card V * Nat.card α.range = Nat.card X := by
    rw [← index_ker, hker]; exact V.card_mul_index
  have hBcard : Nat.card B * Nat.card (V ⊓ C : Subgroup X) = Nat.card C := by
    have h1 := relIndex_ker (f := α.rangeRestrict) (K := C)
    rw [MonoidHom.ker_rangeRestrict, hker] at h1
    change Nat.card (C.map α.rangeRestrict) * _ = _
    rw [← h1]; exact relIndex_mul_card V C
  have hidx : B.index * p ^ k = C.index * Nat.card (V ⊓ C : Subgroup X) := by
    have h1 := B.card_mul_index
    have h2 := C.card_mul_index
    refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B)) ?_
    calc Nat.card B * (B.index * p ^ k) = p ^ k * (Nat.card B * B.index) := by ring
      _ = Nat.card X := by rw [h1, ← hk, hXR]
      _ = Nat.card B * (C.index * Nat.card (V ⊓ C : Subgroup X)) := by rw [← h2, ← hBcard]; ring
  have hcy : IsCyclic (V ⊓ C : Subgroup X) :=
    isCyclic_of_injective (inclusion inf_le_right) (inclusion_injective _)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (V ⊓ C : Subgroup X))
  have hgc := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
    have := congrArg Subtype.val (hexp ⟨g, g.2.1⟩)
    exact this))
  have hfour : Nat.card V = 4 := by
    refine card_four_of_irreducible hp hk hexp hirr hnil B
      (c := Nat.card (V ⊓ C : Subgroup X)) (hidx ▸ Nat.mul_le_mul_right _ hC) ?_
    rw [← hgc]
    rcases (Nat.dvd_prime hp).1 hgp with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ⟨g, g.2.1⟩, ?_, ?_⟩
      · intro h1
        have h1' := congrArg Subtype.val h1
        have : g = 1 := Subtype.ext h1'
        rw [this, orderOf_one] at h
        exact hp.one_lt.ne h
      · rintro _ ⟨c, hc, rfl⟩
        refine Subtype.ext ?_
        have hcg : c * (g : X) = g * c :=
          congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨c, hc⟩ : C) ⟨g, g.2.2⟩)
        change ((α c ⟨g, g.2.1⟩ : V) : X) = g
        rw [hα]
        change c * (g : X) * c⁻¹ = g
        rw [hcg, mul_inv_cancel_right]
  have hMi : M.index = 4 := by
    have h1 := relIndex_mul_card V M
    rw [hinf, card_bot, mul_one, ← relIndex_sup_left M V, hsup, relIndex_top_right] at h1
    have h2 := V.card_mul_index
    have h3 := M.card_mul_index
    rw [← h1] at h3
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := V))) ?_
    rw [h3, ← h2, hfour, mul_comm]
  obtain ⟨f, hf⟩ := exists_perm_hom M hMi
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, hf, eq_bot_iff, ← hD]
    refine fun x hx => ⟨M.normalCore_le hx, mem_centralizer_iff.2 fun v hv => ?_⟩
    refine commute_of_normal_of_disjoint V M.normalCore hVn M.normalCore_normal
      (disjoint_iff.2 (eq_bot_iff.2 ?_)) v x hv hx
    rw [← hinf]
    exact inf_le_inf_left V M.normalCore_le
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h6 : Nat.card α.range = 6 := by
    refine card_six_of_dvd hnil ?_
    have h := card_dvd_of_injective f hinj
    rw [h24, ← hXR, hfour] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) h
  refine ⟨f, ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj, ?_⟩).2⟩
  rw [h24, ← hXR, hfour, h6]

end Fitting

/-- **Proposition B.** A finite solvable group with a cyclic subgroup of index at most 14 that is
not metanilpotent has a quotient isomorphic to `S₄`. -/
theorem exists_surjective_perm_four (G : Type u) [Group G] [Finite G] [hsol : Group.IsSolvable G]
    (C : Subgroup G) [IsCyclic C] (hC : C.index ≤ 14) (hn : ¬ Metanilpotent G) :
    ∃ f : G →* Equiv.Perm (Fin 4), Function.Surjective f := by
  induction hc : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hc
  by_cases hq : ∀ N : Subgroup G, ∀ _ : N.Normal, N ≠ ⊥ → Metanilpotent (G ⧸ N)
  · exact Fitting.exists_surjective_of_minimal hsol C hC hn hq
  obtain ⟨N, hq⟩ := not_forall.1 hq
  obtain ⟨hN, hq⟩ := not_forall.1 hq
  obtain ⟨hNb, hq⟩ := Classical.not_imp.1 hq
  have hlt : Nat.card (G ⧸ N) < Nat.card G := by
    rw [card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.2 hNb)
  have hcy : IsCyclic (C.map (QuotientGroup.mk' N)) :=
    isCyclic_of_surjective _ ((QuotientGroup.mk' N).subgroupMap_surjective C)
  obtain ⟨f, hf⟩ := ih _ hlt (G ⧸ N) (C.map (QuotientGroup.mk' N))
    ((Fitting.index_map_le C _ (QuotientGroup.mk'_surjective N)).trans hC) hq rfl
  exact ⟨f.comp (QuotientGroup.mk' N), hf.comp (QuotientGroup.mk'_surjective N)⟩

end PsiQ2
