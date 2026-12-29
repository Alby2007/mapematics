import PsiQ2.Fitting.PsiFit
import PsiQ2.General.EqualityTools

/-!
# `S₄` and the sharpness of the constant `67/301` (GT Brief 19)

* `psi_perm_four_prod`: `ψ′(S₄ × C_m) = 67/301` when `m` is prime to 6;
* `not_metanilpotent_perm_four_prod`: `S₄ × C_m` is not metanilpotent;
* `Fitting.nonempty_mulEquiv_perm_four`: a group with the element-order spectrum of `S₄`
  is isomorphic to `S₄`.

Unconditional.
-/

namespace PsiQ2

open Finset

namespace Fitting

lemma orderOf_perm_four (σ : Equiv.Perm (Fin 4)) :
    orderOf σ = if σ = 1 then 1 else if σ ^ 2 = 1 then 2 else if σ ^ 3 = 1 then 3 else 4 := by
  have h4 : ∀ τ : Equiv.Perm (Fin 4), τ ^ 2 = 1 ∨ τ ^ 3 = 1 ∨ τ ^ 4 = 1 := by decide +kernel
  split_ifs with h1 h2 h3
  · simp [h1]
  · exact orderOf_eq_prime h2 h1
  · exact orderOf_eq_prime h3 h1
  · have h := (h4 σ).resolve_left h2 |>.resolve_left h3
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h)

lemma psi_perm_four : psi (Equiv.Perm (Fin 4)) = 67 := by
  unfold psi
  simp_rw [orderOf_perm_four]
  decide +kernel

/-- No direct product `S₄ × A` is metanilpotent. -/
theorem not_metanilpotent_perm_four_prod_group (A : Type*) [Group A] :
    ¬ Metanilpotent (Equiv.Perm (Fin 4) × A) := by
  rintro ⟨N, hNn, hN, hQ⟩
  -- `d`, the commutator of a 3-cycle and a transposition, is a 3-cycle in `N`
  obtain ⟨c, t, v, hc, ht, hd, he, hne⟩ : ∃ c t v : Equiv.Perm (Fin 4), c ^ 3 = 1 ∧ t ^ 2 = 1 ∧
      ((c * t)⁻¹ * (t * c)) ^ 3 = 1 ∧
      ((c * t)⁻¹ * (t * c) * (v * ((c * t)⁻¹ * (t * c)) * v⁻¹)) ^ 2 = 1 ∧
      (c * t)⁻¹ * (t * c) * ((c * t)⁻¹ * (t * c) * (v * ((c * t)⁻¹ * (t * c)) * v⁻¹)) ≠
        (c * t)⁻¹ * (t * c) * (v * ((c * t)⁻¹ * (t * c)) * v⁻¹) * ((c * t)⁻¹ * (t * c)) := by
    refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1, ?_⟩
    decide +kernel
  set d := (c * t)⁻¹ * (t * c) with hdef
  have hdN : ((d, 1) : Equiv.Perm (Fin 4) × A) ∈ N := by
    have h1 : (((c, 1) : Equiv.Perm (Fin 4) × A) : (Equiv.Perm (Fin 4) × A) ⧸ N) ^ 3 = 1 := by
      rw [← QuotientGroup.mk_pow, Prod.pow_mk, hc, one_pow]; rfl
    have h2 : (((t, 1) : Equiv.Perm (Fin 4) × A) : (Equiv.Perm (Fin 4) × A) ⧸ N) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, Prod.pow_mk, ht, one_pow]; rfl
    have h := (Group.IsNilpotent.commute_of_orderOf_coprime
      (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h1)
        (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h2) (by norm_num)))).eq
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h
    simpa [hdef] using h
  have heN : ((d * (v * d * v⁻¹), 1) : Equiv.Perm (Fin 4) × A) ∈ N := by
    have h := N.mul_mem hdN (hNn.conj_mem _ hdN (v, 1))
    simpa using h
  have h1 : (⟨_, hdN⟩ : N) ^ 3 = 1 := Subtype.ext (by simp [hd])
  have h2 : (⟨_, heN⟩ : N) ^ 2 = 1 := Subtype.ext (by simp [he])
  have h := (Group.IsNilpotent.commute_of_orderOf_coprime
    (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h1)
      (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h2) (by norm_num)))).eq
  have h' := congrArg (fun z : N => (z : Equiv.Perm (Fin 4) × A).1) h
  exact hne (by simpa using h')

/-- A finite group with the element-order spectrum of `S₄` is isomorphic to `S₄`. -/
theorem nonempty_mulEquiv_perm_four (H : Type*) [Group H] [Fintype H]
    (hsp : (univ : Finset H).val.map orderOf = expand spectrumPermFour) :
    Nonempty (H ≃* Equiv.Perm (Fin 4)) := by
  classical
  have hcard : Nat.card H = 24 := by
    have h := congrArg Multiset.card hsp
    rw [Multiset.card_map, card_expand] at h
    rw [Nat.card_eq_fintype_card]; exact h
  have hord : ∀ g : H, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 := by
    intro g
    have h : orderOf g ∈ (univ : Finset H).val.map orderOf :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ g)
    rw [hsp] at h
    simp only [expand, spectrumPermFour, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Multiset.mem_add, Multiset.mem_replicate, add_zero] at h
    tauto
  have h8 : #{g : H | orderOf g = 3} = 8 := by
    have h := congrArg (Multiset.count 3) hsp
    rw [Multiset.count_map] at h
    simp only [expand, spectrumPermFour] at h
    simp only [Finset.card, Finset.filter_val, eq_comm (a := (3 : ℕ))] at h ⊢
    rw [h]; decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsyl : ∀ P : Sylow 3 H, Nat.card P = 3 := fun P => by
    rw [Sylow.card_eq_multiplicity, hcard]
    have : (24 : ℕ).factorization 3 = 1 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 * 5 ^ 0 by norm_num, fac235]; norm_num
    rw [this, pow_one]
  -- an element of order 3 in every Sylow subgroup makes the Sylow subgroup unique
  have hnot : ∀ x : H, orderOf x = 3 → ¬ ∀ P : Sylow 3 H, x ∈ P := by
    intro x hx hall
    have hP : ∀ P : Sylow 3 H, (P : Subgroup H) = Subgroup.zpowers x := fun P =>
      (Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 (hall P))
        (by rw [Nat.card_zpowers, hx]; exact (hsyl P).le)).symm
    have hle : #{g : H | orderOf g = 3} ≤ #((Subgroup.zpowers x : Set H).toFinset) := by
      refine Finset.card_le_card fun g hg => ?_
      have hg3 : orderOf g = 3 := (Finset.mem_filter.1 hg).2
      have hpg : IsPGroup 3 (Subgroup.zpowers g) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg3, pow_one])
      obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
      rw [Set.mem_toFinset, SetLike.mem_coe, ← hP Q]
      exact hQ (Subgroup.mem_zpowers g)
    rw [h8, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hle
    have : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hx]
    have h2 : Nat.card (Subgroup.zpowers x : Set H) = 3 := this
    omega
  obtain ⟨P₀⟩ : Nonempty (Sylow 3 H) := inferInstance
  obtain ⟨y, hy⟩ : ∃ y : H, orderOf y = 3 := by
    have : 0 < #{g : H | orderOf g = 3} := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 this
    exact ⟨y, (Finset.mem_filter.1 hy).2⟩
  have hindex : (P₀ : Subgroup H).index = 8 := by
    have h := Subgroup.card_mul_index (P₀ : Subgroup H)
    have h3 : Nat.card (P₀ : Subgroup H) = 3 := hsyl P₀
    rw [h3, hcard] at h; omega
  have hn4 : Nat.card (Sylow 3 H) = 4 := by
    have hd : Nat.card (Sylow 3 H) ∣ 8 := hindex ▸ Sylow.card_dvd_index P₀
    have hm := card_sylow_modEq_one 3 H
    have hne : Nat.card (Sylow 3 H) ≠ 1 := by
      intro h1
      have hsub : Subsingleton (Sylow 3 H) := (Nat.card_eq_one_iff_unique.1 h1).1
      have hpg : IsPGroup 3 (Subgroup.zpowers y) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
      obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
      exact hnot y hy fun P => Subsingleton.elim Q P ▸ hQ (Subgroup.mem_zpowers y)
    have hle := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    interval_cases h : Nat.card (Sylow 3 H) <;> omega
  set φ : H →* Equiv.Perm (Sylow 3 H) := MulAction.toPermHom H (Sylow 3 H) with hφ
  have hker : ∀ g ∈ φ.ker, ∀ P : Sylow 3 H, g ∈ Subgroup.normalizer (P : Set H) := by
    intro g hg P
    rw [← Sylow.smul_eq_iff_mem_normalizer]
    exact congrArg (fun σ : Equiv.Perm (Sylow 3 H) => σ P) (MonoidHom.mem_ker.1 hg)
  have h3 : ¬ 3 ∣ Nat.card φ.ker := by
    intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h
    have hx' : orderOf (x : H) = 3 := by rw [Subgroup.orderOf_coe, hx]
    refine hnot x hx' fun P => ?_
    have hpg : IsPGroup 3 (Subgroup.zpowers (x : H)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx', pow_one])
    have hle : Subgroup.zpowers (x : H) ⊓ Subgroup.normalizer (P : Set H) =
        Subgroup.zpowers (x : H) ⊓ P := hpg.inf_normalizer_sylow P
    have hmem : (x : H) ∈ Subgroup.zpowers (x : H) ⊓ Subgroup.normalizer (P : Set H) :=
      ⟨Subgroup.mem_zpowers _, hker x x.2 P⟩
    rw [hle] at hmem
    exact hmem.2
  have h6 : Nat.card φ.ker ∣ 6 := by
    have h1 : Nat.card φ.ker ∣ Nat.card (Subgroup.normalizer (P₀ : Set H)) :=
      Subgroup.card_dvd_of_le fun g hg => hker g hg P₀
    have h2 := Subgroup.card_mul_index (Subgroup.normalizer (P₀ : Set H))
    rw [← Sylow.card_eq_index_normalizer P₀, hn4, hcard] at h2
    have h5 : Nat.card (Subgroup.normalizer (P₀ : Set H)) = 6 := by omega
    rwa [h5] at h1
  have h2 : Nat.card φ.ker ≠ 2 := by
    intro h
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (p := 2) (G := φ.ker) (by rw [h])
    have hz1 : z ≠ 1 := by
      rintro rfl; rw [orderOf_one] at hz; omega
    obtain ⟨w, -, hw⟩ := (Nat.card_eq_two_iff' (1 : φ.ker)).1 h
    have hconj : y * z * y⁻¹ ∈ φ.ker := φ.normal_ker.conj_mem _ z.2 y
    have hc1 : (⟨_, hconj⟩ : φ.ker) ≠ 1 := by
      intro hc
      have hc' : y * (z : H) * y⁻¹ = 1 := congrArg Subtype.val hc
      exact hz1 (Subtype.ext (conj_eq_one_iff.1 hc'))
    have heq : y * (z : H) * y⁻¹ = z := congrArg Subtype.val ((hw _ hc1).trans (hw _ hz1).symm)
    have hcomm : Commute y (z : H) := mul_inv_eq_iff_eq_mul.1 heq
    have hz' : orderOf (z : H) = 2 := by rw [Subgroup.orderOf_coe, hz]
    have h6' : orderOf (y * (z : H)) = 6 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hy, hz']; norm_num), hy, hz']
    rcases hord (y * z) with h | h | h | h <;> omega
  have h1 : Nat.card φ.ker = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) h6
    interval_cases h : Nat.card φ.ker <;> omega
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).1 (Subgroup.card_eq_one.1 h1)
  let e : Sylow 3 H ≃ Fin 4 := Finite.equivFinOfCardEq hn4
  let ψ : H →* Equiv.Perm (Fin 4) := (e.permCongrHom : _ →* _).comp φ
  have hψ : Function.Injective ψ := (e.permCongrHom).injective.comp hinj
  refine ⟨MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).2 ⟨hψ, ?_⟩)⟩
  rw [← Nat.card_eq_fintype_card, hcard]
  simp [Fintype.card_perm]; decide

end Fitting

/-- `S₄ × C_m` is not metanilpotent. (The hypothesis on `m` is not needed for this; it is the
range in which the bound `67/301` is attained.) -/
theorem not_metanilpotent_perm_four_prod (m : ℕ) (_hm : m.Coprime 6) :
    ¬ Metanilpotent (Equiv.Perm (Fin 4) × Multiplicative (ZMod m)) :=
  Fitting.not_metanilpotent_perm_four_prod_group _

/-- `ψ′(S₄ × C_m) = 67/301` when `m` is prime to 6. -/
theorem psi_perm_four_prod (m : ℕ) [NeZero m] (hm : m.Coprime 6) :
    301 * psi (Equiv.Perm (Fin 4) × Multiplicative (ZMod m)) = 67 * psiC (24 * m) := by
  have h24 : Nat.Coprime 24 m := by
    have h : Nat.Coprime (6 ^ 3) m := Nat.Coprime.pow_left 3 hm.symm
    exact Nat.Coprime.coprime_dvd_left (by norm_num) h
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by rw [Fintype.card_perm]; decide
  have hcm : Fintype.card (Multiplicative (ZMod m)) = m := by simp [ZMod.card]
  rw [psi_prod_of_coprime _ _ (by rw [hcard, hcm]; exact h24), Fitting.psi_perm_four,
    psiC_mul_coprime h24, psiC_eq_zmod m]
  have h : psiC 24 = 301 := by
    rw [show (24 : ℕ) = 8 * 3 by norm_num, psiC_mul_coprime (by norm_num),
      Fitting.psiC_vals.2.2.2.2.2.1, Fitting.psiC_vals.2.1]
  rw [h]; ring

end PsiQ2
