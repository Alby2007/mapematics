import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A cyclic subgroup of small index makes a group solvable (GT Brief 20)

`isSolvable_of_cyclic_index_le_eleven`: a finite group with a cyclic subgroup of index at
most 11 is solvable. The bound is best possible, since the alternating group of degree 5 has a
cyclic subgroup of index 12. The proof uses Burnside's transfer theorem and the simplicity of
that group. Unconditional.
-/

namespace PsiQ2

open Subgroup

universe u

namespace Fitting

/-- The action on the cosets of a subgroup of index `n`, as a map to `Perm (Fin n)`. -/
lemma exists_perm_hom {H : Type*} [Group H] [Finite H] (M : Subgroup H) {n : ℕ}
    (hn : M.index = n) : ∃ f : H →* Equiv.Perm (Fin n), f.ker = M.normalCore := by
  have e : H ⧸ M ≃ Fin n := Finite.equivFinOfCardEq (by rw [← hn, index_eq_card])
  refine ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (H ⧸ M)), ?_⟩
  rw [normalCore_eq_ker]
  ext x
  simp [MonoidHom.mem_ker]

lemma isSolvable_perm_fin {n : ℕ} (hn : n ≤ 4) : Group.IsSolvable (Equiv.Perm (Fin n)) := by
  have h : Group.IsSolvable (alternatingGroup (Fin n)) := alternatingGroup.isSolvable (by simpa)
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin n)).subtype Equiv.Perm.sign
    (fun x hx => ⟨⟨x, Equiv.Perm.mem_alternatingGroup.2 hx⟩, rfl⟩)

lemma index_comap_subtype_le {H : Type*} [Group H] [Finite H] (C N : Subgroup H) :
    (C.subgroupOf N).index ≤ C.index := by
  have h := relIndex_le_of_le_right (H := C) (le_top : N ≤ ⊤)
    (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)
  rwa [relIndex_top_right] at h

lemma index_map_le {H Q : Type*} [Group H] [Finite H] [Group Q] (C : Subgroup H) (f : H →* Q)
    (hf : Function.Surjective f) : (C.map f).index ≤ C.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_map_dvd C hf)

/-- A cyclic maximal subgroup of a finite simple group is trivial. -/
lemma bot_of_isCoatom_of_isCyclic {H : Type*} [Group H] [Finite H] [IsSimpleGroup H]
    (C : Subgroup H) [IsCyclic C] (hC : IsCoatom C) : C = ⊥ := by
  by_contra hbot
  have hcomm : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨a, ha⟩ : C) ⟨b, hb⟩)
  obtain ⟨p, hp, hpC⟩ := Nat.exists_prime_and_dvd (fun h => hbot (card_eq_one.1 h))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p C) := inferInstance
  set P : Subgroup H := (P₀ : Subgroup C).map C.subtype with hP
  have hPC : P ≤ C := by rw [hP]; exact map_subtype_le _
  have hPp : IsPGroup p P := P₀.isPGroup.map _
  have hPcard : Nat.card P = Nat.card P₀ :=
    Nat.card_congr ((P₀ : Subgroup C).equivMapOfInjective _ C.subtype_injective).symm.toEquiv
  have hPbot : P ≠ ⊥ := by
    intro h
    have h1 : Nat.card P₀ = 1 := by rw [← hPcard, h, card_bot]
    exact P₀.not_dvd_index (by
      have := (P₀ : Subgroup C).card_mul_index
      rw [show Nat.card (P₀ : Subgroup C) = 1 from h1, one_mul] at this
      rw [this]; exact hpC)
  have hnorm : normalizer (P : Set H) = C := by
    have hle : C ≤ normalizer (P : Set H) := fun c hc => by
      rw [mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rwa [hcomm c hc x (hPC hx), mul_inv_cancel_right]
      · intro hx
        have h2 := hcomm c hc _ (hPC hx)
        have : c * x * c⁻¹ = x := by
          have h3 : c * (c * x * c⁻¹) * c⁻¹ = c * x * c⁻¹ := by rw [h2]; group
          have h4 := mul_right_cancel h3
          have h5 := mul_left_cancel (h4.trans (by group : c * x = c * x))
          exact h5
        rwa [this] at hx
    rcases hC.le_iff.1 hle with h | h
    · have hn : P.Normal := normalizer_eq_top_iff.1 h
      rcases hn.eq_bot_or_eq_top with h1 | h1
      · exact absurd h1 hPbot
      · exact absurd (top_le_iff.1 (h1 ▸ hPC)) hC.1
    · exact h
  have hPidx : ¬ p ∣ P.index := by
    intro hd
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hPp
    have hdvd : p ^ (n + 1) ∣ Nat.card H := by
      rw [← P.card_mul_index, hn, pow_succ]; exact Nat.mul_dvd_mul_left _ hd
    have h1 := Sylow.prime_dvd_card_quotient_normalizer hdvd hn
    have h2 : p ∣ P.relIndex C := by
      rw [← hnorm]; exact h1
    refine P₀.not_dvd_index ?_
    have h3 : P.subgroupOf C = P₀ := by
      rw [hP]; exact comap_map_eq_self_of_injective C.subtype_injective _
    rwa [relIndex, h3] at h2
  let S : Sylow p H := hPp.toSylow hPidx
  have hS : (S : Subgroup H) = P := rfl
  have hcent : normalizer (S : Set H) ≤ centralizer (S : Set H) := by
    change normalizer (P : Set H) ≤ centralizer (P : Set H)
    rw [hnorm]
    exact fun c hc => mem_centralizer_iff.2 fun x hx => hcomm x (hPC hx) c hc
  have hcompl := MonoidHom.ker_transferSylow_isComplement' S hcent
  rcases (inferInstance : (MonoidHom.transferSylow S hcent).ker.Normal).eq_bot_or_eq_top with h | h
  · rw [h, isComplement'_bot_left, hS] at hcompl
    exact hC.1 (top_le_iff.1 (hcompl ▸ hPC))
  · rw [h, isComplement'_top_left, hS] at hcompl
    exact hPbot hcompl

lemma order_even_perm_five : ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 →
    σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 5 = 1 := by decide +kernel

/-- A finite simple group with a cyclic subgroup of index 10 does not embed in `S₅`, unless it
is commutative. -/
lemma false_of_perm_five {H : Type*} [Group H] [Finite H] [IsSimpleGroup H]
    (hnc : ¬ ∀ a b : H, a * b = b * a) (C : Subgroup H) [IsCyclic C] (hC : C.index = 10)
    (f : H →* Equiv.Perm (Fin 5)) (hf : Function.Injective f) : False := by
  have hsign : ∀ x, Equiv.Perm.sign (f x) = 1 := by
    rcases (inferInstance : (Equiv.Perm.sign.comp f).ker.Normal).eq_bot_or_eq_top with h | h
    · have hi := (MonoidHom.ker_eq_bot_iff _).1 h
      exact absurd (fun a b => hi (by rw [map_mul, map_mul, mul_comm])) hnc
    · exact fun x => MonoidHom.mem_ker.1 (h ▸ mem_top x : x ∈ (Equiv.Perm.sign.comp f).ker)
  let g : H →* alternatingGroup (Fin 5) :=
    f.codRestrict _ fun x => Equiv.Perm.mem_alternatingGroup.2 (hsign x)
  have hg : Function.Injective g := fun a b h => hf (congrArg Subtype.val h)
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hr : Nat.card g.range = Nat.card H :=
    Nat.card_congr (MonoidHom.ofInjective hg).symm.toEquiv
  have hidx := g.range.card_mul_index
  rw [hr, hA] at hidx
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
  have hCc : Nat.card C ∣ 2 ∨ Nat.card C ∣ 3 ∨ Nat.card C ∣ 5 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hc, ← orderOf_injective C.subtype C.subtype_injective,
      ← orderOf_injective f hf]
    rcases order_even_perm_five _ (hsign (C.subtype c)) with h | h | h
    · exact Or.inl (orderOf_dvd_of_pow_eq_one h)
    · exact Or.inr (Or.inl (orderOf_dvd_of_pow_eq_one h))
    · exact Or.inr (Or.inr (orderOf_dvd_of_pow_eq_one h))
  have hHC := C.card_mul_index
  rw [hC] at hHC
  rw [← hHC] at hidx
  have hC4 : Nat.card C = 1 ∨ Nat.card C = 2 ∨ Nat.card C = 3 ∨ Nat.card C = 5 := by
    rcases hCc with h | h | h
    · rcases (Nat.dvd_prime Nat.prime_two).1 h with h | h <;> simp [h]
    · rcases (Nat.dvd_prime Nat.prime_three).1 h with h | h <;> simp [h]
    · rcases (Nat.dvd_prime Nat.prime_five).1 h with h | h <;> simp [h]
  -- orders 10 and 20 are excluded by a normal Sylow 5-subgroup
  have key : ∀ n, Nat.card H = 5 * n → n = 2 ∨ n = 4 → False := by
    intro n hn hn'
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨P⟩ : Nonempty (Sylow 5 H) := inferInstance
    have hPc : Nat.card P = 5 := by
      rw [P.card_eq_multiplicity, hn]
      rcases hn' with rfl | rfl
      · rw [show 5 * 2 = 5 ^ 1 * 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.factorization_eq_zero_of_not_dvd, Nat.prime_five.factorization_self]
      · rw [show 5 * 4 = 5 ^ 1 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.factorization_eq_zero_of_not_dvd, Nat.prime_five.factorization_self]
    have hPi : (P : Subgroup H).index = n := by
      have := (P : Subgroup H).card_mul_index
      rw [show Nat.card (P : Subgroup H) = 5 from hPc, hn] at this
      omega
    have h1 := P.card_dvd_index
    rw [hPi] at h1
    have h2 := card_sylow_modEq_one 5 H
    have h3 : Nat.card (Sylow 5 H) = 1 := by
      have := Nat.le_of_dvd (by omega) h1
      unfold Nat.ModEq at h2
      omega
    have : Subsingleton (Sylow 5 H) := (Nat.card_eq_one_iff_unique.1 h3).1
    rcases P.normal_of_subsingleton.eq_bot_or_eq_top with h | h
    · have : Nat.card (P : Subgroup H) = 1 := by rw [h, card_bot]
      have h5 : Nat.card (P : Subgroup H) = 5 := hPc
      omega
    · rw [h, index_top] at hPi; omega
  rcases hC4 with h | h | h | h <;> rw [h] at hHC hidx
  · exact key 2 (by omega) (Or.inl rfl)
  · exact key 4 (by omega) (Or.inr rfl)
  · have h2 : g.range.index = 2 := by omega
    have hs : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    rcases (normal_of_index_eq_two h2).eq_bot_or_eq_top with h3 | h3
    · rw [h3, card_bot] at hr; omega
    · rw [h3, index_top] at h2; omega
  · omega

end Fitting

/-- **Proposition A.** A finite group with a cyclic subgroup of index at most 11 is solvable. -/
theorem isSolvable_of_cyclic_index_le_eleven (H : Type u) [Group H] [Finite H]
    (C : Subgroup H) [IsCyclic C] (hC : C.index ≤ 11) : Group.IsSolvable H := by
  classical
  induction hn : Nat.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  subst hn
  by_contra hns
  have hnc : ¬ ∀ a b : H, a * b = b * a := fun h => hns (Group.isSolvable_of_comm h)
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnc fun a b => Subsingleton.elim _ _
  have hsimple : IsSimpleGroup H := by
    refine ⟨fun N hN => ?_⟩
    by_contra hcon
    obtain ⟨hNb, hNt⟩ := not_or.1 hcon
    have hcard := N.card_mul_index
    have h1 : 1 < Nat.card N := one_lt_card_iff_ne_bot N |>.2 hNb
    have h2 : N.index ≠ 1 := fun h => hNt (index_eq_one.1 h)
    have h3 : N.index ≠ 0 := index_ne_zero_of_finite
    have hlt1 : Nat.card N < Nat.card H := by
      rw [← hcard]; exact lt_mul_of_one_lt_right (by omega) (by omega)
    have hlt2 : Nat.card (H ⧸ N) < Nat.card H := by
      rw [← hcard, ← index_eq_card]; exact lt_mul_of_one_lt_left (by omega) h1
    have hcy1 : IsCyclic (C.subgroupOf N) :=
      isCyclic_of_injective (N.subtype.subgroupComap C) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : C => (z : H)) h))
    have hcy2 : IsCyclic (C.map (QuotientGroup.mk' N)) :=
      isCyclic_of_surjective _ ((QuotientGroup.mk' N).subgroupMap_surjective C)
    have hs1 : Group.IsSolvable N :=
      ih _ hlt1 N (C.subgroupOf N) ((Fitting.index_comap_subtype_le C N).trans hC) rfl
    have hs2 : Group.IsSolvable (H ⧸ N) :=
      ih _ hlt2 (H ⧸ N) (C.map (QuotientGroup.mk' N))
        ((Fitting.index_map_le C _ (QuotientGroup.mk'_surjective N)).trans hC) rfl
    exact hns (Group.isSolvable_of_subgroup_quotient N)
  have hCtop : C ≠ ⊤ := by
    rintro rfl
    exact hnc fun a b => congrArg Subtype.val
      (IsCyclic.commGroup.mul_comm (⟨a, mem_top a⟩ : (⊤ : Subgroup H)) ⟨b, mem_top b⟩)
  obtain ⟨M, hM, hCM⟩ := (eq_top_or_exists_le_coatom C).resolve_left hCtop
  have hprod := relIndex_mul_index hCM
  obtain ⟨f, hf⟩ := Fitting.exists_perm_hom M rfl
  have hfinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, hf]
    rcases M.normalCore_normal.eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd (top_le_iff.1 (h ▸ M.normalCore_le)) hM.1
  have hm : 5 ≤ M.index := by
    by_contra h
    have := Fitting.isSolvable_perm_fin (n := M.index) (by omega)
    exact hns (Group.isSolvable_of_isSolvable_injective hfinj)
  have hj0 : C.relIndex M ≠ 0 := fun h => by
    rw [h, zero_mul] at hprod; exact index_ne_zero_of_finite hprod.symm
  have hj : C.relIndex M ≤ 2 := by
    by_contra h
    have : 3 * 5 ≤ C.relIndex M * M.index := Nat.mul_le_mul (by omega) hm
    omega
  obtain h1 | h2 : C.relIndex M = 1 ∨ C.relIndex M = 2 := by omega
  · have hMC : M = C := le_antisymm (relIndex_eq_one.1 h1) hCM
    have hb := Fitting.bot_of_isCoatom_of_isCyclic C (hMC ▸ hM)
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hz : zpowers x = ⊤ := by
      refine ((hMC ▸ hM : IsCoatom C).2 _ (hb ▸ bot_lt_iff_ne_bot.2 ?_))
      rwa [Ne, zpowers_eq_bot]
    refine hnc fun a b => ?_
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 (hz ▸ mem_top a : a ∈ zpowers x)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 (hz ▸ mem_top b : b ∈ zpowers x)
    rw [← zpow_add, ← zpow_add, add_comm]
  · rw [h2] at hprod
    have hm5 : M.index = 5 := by omega
    obtain ⟨f', hf'⟩ := Fitting.exists_perm_hom M hm5
    refine Fitting.false_of_perm_five hnc C (by omega) f' ?_
    rw [← MonoidHom.ker_eq_bot_iff, hf', ← hf, MonoidHom.ker_eq_bot_iff]
    exact hfinj

end PsiQ2
