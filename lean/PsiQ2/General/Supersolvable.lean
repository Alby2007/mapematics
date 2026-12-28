import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Supersolvable groups (GT Brief 16, S1)

A group is supersolvable when it has a finite series of normal subgroups from
`⊥` to `⊤` with cyclic factors.  The pinned mathlib has no such definition.
This file defines the property, shows that it passes to isomorphic groups and
to extensions by a normal cyclic subgroup, and proves it for cyclic groups and
finite nilpotent groups.  Two tests of the definition close the file: it
implies solvability, and the solvable group `A₄` does not satisfy it.
Unconditional.
-/

namespace PsiQ2

open scoped commutatorElement

universe u v

/-- A normal series of `G` from `⊥` to `⊤` with cyclic factors.  Since `H i` is
normal, `H (i + 1) = H i ⊔ ⟨x⟩` says that `H (i + 1) / H i` is cyclic. -/
def IsSupersolvable (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H n = ⊤ ∧
    ∀ i < n, (H i).Normal ∧ ∃ x : G, H (i + 1) = H i ⊔ Subgroup.zpowers x

/-- Supersolvability passes along an isomorphism. -/
theorem IsSupersolvable.of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') (h : IsSupersolvable G) : IsSupersolvable G' := by
  obtain ⟨n, H, h0, hn, hs⟩ := h
  refine ⟨n, fun i => (H i).map e.toMonoidHom, ?_, ?_, fun i hi => ?_⟩
  · simp only [h0, Subgroup.map_bot]
  · simp only [hn]
    exact Subgroup.map_top_of_surjective _ e.surjective
  · obtain ⟨hN, x, hx⟩ := hs i hi
    refine ⟨hN.map _ e.surjective, e x, ?_⟩
    simp only [hx, Subgroup.map_sup, MonoidHom.map_zpowers]
    rfl

/-- The preimage of `A ⊔ ⟨x̄⟩` in `G` is the preimage of `A` joined with `⟨x⟩`. -/
lemma comap_mk'_sup_zpowers {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (A : Subgroup (G ⧸ N)) (x : G) :
    (A ⊔ Subgroup.zpowers (QuotientGroup.mk' N x)).comap (QuotientGroup.mk' N) =
      A.comap (QuotientGroup.mk' N) ⊔ Subgroup.zpowers x := by
  have hA : (A.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = A :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) A
  have hker : (QuotientGroup.mk' N).ker ≤
      A.comap (QuotientGroup.mk' N) ⊔ Subgroup.zpowers x :=
    le_trans (Subgroup.ker_le_comap _ A) le_sup_left
  rw [← Subgroup.comap_map_eq_self hker, Subgroup.map_sup, hA, MonoidHom.map_zpowers]

/-- **Extension.**  A group with a normal cyclic subgroup and a supersolvable
quotient by it is supersolvable. -/
theorem IsSupersolvable.of_quotient {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsCyclic N) (h : IsSupersolvable (G ⧸ N)) : IsSupersolvable G := by
  obtain ⟨n, H, h0, hn, hs⟩ := h
  obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq N).mp hN
  let K : ℕ → Subgroup G := fun i =>
    Nat.casesOn i ⊥ fun j => (H j).comap (QuotientGroup.mk' N)
  refine ⟨n + 1, K, rfl, ?_, fun i hi => ?_⟩
  · change (H n).comap (QuotientGroup.mk' N) = ⊤
    rw [hn, Subgroup.comap_top]
  · cases i with
    | zero =>
      refine ⟨(inferInstance : (⊥ : Subgroup G).Normal), z, ?_⟩
      change (H 0).comap (QuotientGroup.mk' N) = ⊥ ⊔ Subgroup.zpowers z
      rw [h0, bot_sup_eq, hz, MonoidHom.comap_bot, QuotientGroup.ker_mk']
    | succ j =>
      obtain ⟨hHj, y, hy⟩ := hs j (Nat.lt_of_succ_lt_succ hi)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      refine ⟨hHj.comap _, x, ?_⟩
      change (H (j + 1)).comap (QuotientGroup.mk' N) =
        (H j).comap (QuotientGroup.mk' N) ⊔ Subgroup.zpowers x
      rw [hy, comap_mk'_sup_zpowers]

/-- A cyclic group is supersolvable. -/
theorem IsSupersolvable.of_isCyclic (G : Type u) [Group G] [IsCyclic G] :
    IsSupersolvable G := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  refine ⟨1, fun i => Nat.casesOn i ⊥ fun _ => ⊤, rfl, rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  refine ⟨(inferInstance : (⊥ : Subgroup G).Normal), x, ?_⟩
  change (⊤ : Subgroup G) = ⊥ ⊔ Subgroup.zpowers x
  rw [bot_sup_eq, hx]

/-- A finite nilpotent group is supersolvable. -/
theorem IsSupersolvable.of_isNilpotent (G : Type u) [Group G] [Finite G]
    (hG : Group.IsNilpotent G) : IsSupersolvable G := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · exact IsSupersolvable.of_isCyclic G
    · obtain ⟨⟨z, hz⟩, hz1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
        (Group.IsNilpotent.center_ne_bot (G := G))
      have hz1 : z ≠ 1 := fun h => hz1' (Subtype.ext h)
      have hnorm : (Subgroup.zpowers z).Normal := by
        refine ⟨fun g hg y => ?_⟩
        have hgc : g ∈ Subgroup.center G := (Subgroup.zpowers_le.mpr hz) hg
        rw [Subgroup.mem_center_iff.mp hgc y, mul_inv_cancel_right]
        exact hg
      have hlt : Nat.card (G ⧸ Subgroup.zpowers z) < m := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z)
        have hone : 1 < Nat.card (Subgroup.zpowers z) := by
          rw [Subgroup.one_lt_card_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]
          exact hz1
        have hpos : 0 < Nat.card (G ⧸ Subgroup.zpowers z) := Nat.card_pos
        rw [← hcard, hmul]
        exact lt_mul_of_one_lt_right hpos hone
      exact IsSupersolvable.of_quotient (Subgroup.zpowers z) inferInstance
        (ih _ hlt (G ⧸ Subgroup.zpowers z) inferInstance rfl)

/-! ### Two tests of the definition -/

/-- If `A` is normal, commutators of `A ⊔ ⟨x⟩` lie in `A`. -/
lemma commutator_sup_zpowers_le {G : Type u} [Group G] (A : Subgroup G) [A.Normal] (x : G) :
    ⁅A ⊔ Subgroup.zpowers x, A ⊔ Subgroup.zpowers x⁆ ≤ A := by
  have key : ∀ g ∈ A ⊔ Subgroup.zpowers x,
      ∃ k : ℤ, QuotientGroup.mk' A g = QuotientGroup.mk' A x ^ k := by
    intro g hg
    obtain ⟨a, ha, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    refine ⟨k, ?_⟩
    have ha1 : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [map_mul, ha1, one_mul, map_zpow]
  rw [Subgroup.commutator_le]
  intro g hg h hh
  obtain ⟨k, hk⟩ := key g hg
  obtain ⟨l, hl⟩ := key h hh
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change QuotientGroup.mk' A ⁅g, h⁆ = 1
  rw [map_commutatorElement, hk, hl, commutatorElement_eq_one_iff_commute]
  exact ((Commute.refl _).zpow_left k).zpow_right l

/-- Test 1: a supersolvable group is solvable. -/
theorem IsSupersolvable.isSolvable {G : Type u} [Group G] (h : IsSupersolvable G) :
    Group.IsSolvable G := by
  obtain ⟨n, H, h0, hn, hs⟩ := h
  have hle : ∀ k ≤ n, Subgroup.derivedSeries G k ≤ H (n - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hn]
      exact le_top
    | succ k ih =>
      intro hk
      obtain ⟨hN, x, hx⟩ := hs (n - (k + 1)) (by omega)
      have hidx : n - (k + 1) + 1 = n - k := by omega
      rw [hidx] at hx
      rw [Subgroup.derivedSeries_succ]
      refine le_trans (Subgroup.commutator_mono (ih (by omega)) (ih (by omega))) ?_
      rw [hx]
      exact commutator_sup_zpowers_le _ x
  refine ⟨⟨n, le_bot_iff.mp ?_⟩⟩
  have h := hle n le_rfl
  rwa [Nat.sub_self, h0] at h

/-- A nontrivial supersolvable group has a nontrivial normal cyclic subgroup. -/
theorem IsSupersolvable.exists_normal_zpowers {G : Type u} [Group G] [Nontrivial G]
    (h : IsSupersolvable G) : ∃ x : G, x ≠ 1 ∧ (Subgroup.zpowers x).Normal := by
  classical
  obtain ⟨n, H, h0, hn, hs⟩ := h
  have hex : ∃ i, H i ≠ ⊥ := ⟨n, by rw [hn]; exact top_ne_bot⟩
  have hspec : H (Nat.find hex) ≠ ⊥ := Nat.find_spec hex
  have hle : Nat.find hex ≤ n := Nat.find_min' hex (by rw [hn]; exact top_ne_bot)
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hspec (by rw [h, h0])
  have hjbot : H j = ⊥ := by
    by_contra hne
    exact Nat.find_min hex (by omega) hne
  obtain ⟨-, x, hx⟩ := hs j (by omega)
  rw [hjbot, bot_sup_eq] at hx
  rw [hj] at hspec hle
  refine ⟨x, fun h1 => hspec ?_, ?_⟩
  · rw [hx, h1, Subgroup.zpowers_one_eq_bot]
  · rw [← hx]
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact (hs (j + 1) hlt).1
    · rw [heq, hn]
      infer_instance

/-- Test 2: the alternating group `A₄`, which is solvable, is not
supersolvable. -/
theorem not_isSupersolvable_alternatingGroup_four :
    ¬ IsSupersolvable (alternatingGroup (Fin 4)) := by
  have hpow : ∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide +kernel
  have hconj : ∀ x : alternatingGroup (Fin 4), x ≠ 1 → ∃ g : alternatingGroup (Fin 4),
      g * x * g⁻¹ ≠ 1 ∧ g * x * g⁻¹ ≠ x ∧ g * x * g⁻¹ ≠ x ^ 2 := by decide +kernel
  intro h
  have : Nontrivial (alternatingGroup (Fin 4)) :=
    alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨x, hx1, hxN⟩ := h.exists_normal_zpowers
  obtain ⟨g, hg1, hgx, hgx2⟩ := hconj x hx1
  have hmem : g * x * g⁻¹ ∈ Subgroup.zpowers x :=
    hxN.conj_mem x (Subgroup.mem_zpowers x) g
  rw [(isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf] at hmem
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hmem
  have hk3 : k < 3 := by
    refine lt_of_lt_of_le (Finset.mem_range.mp hk) ?_
    rcases hpow x with h2 | h3
    · exact (orderOf_le_of_pow_eq_one two_pos h2).trans (by norm_num)
    · exact orderOf_le_of_pow_eq_one three_pos h3
  change x ^ k = g * x * g⁻¹ at hkx
  interval_cases k
  · exact hg1 (by rw [← hkx, pow_zero])
  · exact hgx (by rw [← hkx, pow_one])
  · exact hgx2 hkx.symm

end PsiQ2
