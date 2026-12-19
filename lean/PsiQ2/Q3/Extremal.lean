import PsiQ2.General.CoprimeActions
import PsiQ2.General.CyclicArithmetic
import PsiQ2.Parametric.ExtremalConstruction
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# The extremal group of order `63`

This file constructs the extremal group explicitly as a semidirect product
`Multiplicative (ZMod 7) ⋊ Multiplicative (ZMod 9)`.  The generator
`Multiplicative.ofAdd 1` of the cyclic group of order `9` acts on the cyclic
group of order `7` by squaring.  Since `2` has order `3` modulo `7`, the kernel
of this action has order `3`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

abbrev C7 : Type := Multiplicative (ZMod 7)
abbrev C9 : Type := Multiplicative (ZMod 9)

/-- The standard generator of the cyclic group of order `7`. -/
def c7gen : C7 := Multiplicative.ofAdd (1 : ZMod 7)

/-- The standard generator of the cyclic group of order `9`. -/
def c9gen : C9 := Multiplicative.ofAdd (1 : ZMod 9)

lemma orderOf_c7gen : orderOf c7gen = 7 := by
  rw [c7gen, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma orderOf_c9gen : orderOf c9gen = 9 := by
  rw [c9gen, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma pow_seven_eq_one_c7 (x : C7) : x ^ 7 = 1 := by
  have hcard : Fintype.card C7 = 7 := by simp [C7]
  have h := pow_card_eq_one (x := x)
  rwa [hcard] at h

lemma pow_eight_eq_self_c7 (x : C7) : x ^ 8 = x := by
  calc
    x ^ 8 = x ^ 7 * x := by rw [pow_succ]
    _ = x := by rw [pow_seven_eq_one_c7 x, one_mul]

/-- Squaring, viewed as an automorphism of the cyclic group of order `7`.
Its inverse is the fourth-power map. -/
noncomputable def c7AutTwo : MulAut C7 :=
  (powMonoidHom 2 : C7 →* C7).toMulEquiv (powMonoidHom 4 : C7 →* C7)
    (by
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply, powMonoidHom_apply, MonoidHom.id_apply]
      calc
        (x ^ 2) ^ 4 = x ^ 8 := by rw [← pow_mul]
        _ = x := pow_eight_eq_self_c7 x)
    (by
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply, powMonoidHom_apply, MonoidHom.id_apply]
      calc
        (x ^ 4) ^ 2 = x ^ 8 := by rw [← pow_mul]
        _ = x := pow_eight_eq_self_c7 x)

lemma c7AutTwo_apply (x : C7) : c7AutTwo x = x ^ 2 := rfl

lemma c7AutTwo_pow_three : c7AutTwo ^ 3 = 1 := by
  ext x
  change ((x ^ 2) ^ 2) ^ 2 = x
  calc
    ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by rw [← pow_mul, ← pow_mul]
    _ = x := pow_eight_eq_self_c7 x

lemma c7AutTwo_apply_gen_ne : c7AutTwo c7gen ≠ c7gen := by
  intro h
  have hsq : c7AutTwo c7gen = c7gen ^ 2 := rfl
  rw [hsq] at h
  have hadd : (2 : ZMod 7) = 1 := by
    change Multiplicative.ofAdd (2 : ZMod 7) = Multiplicative.ofAdd (1 : ZMod 7) at h
    exact Multiplicative.ofAdd.injective h
  exact (by decide : (2 : ZMod 7) ≠ 1) hadd

lemma c7AutTwo_ne_one : c7AutTwo ≠ 1 := by
  intro h
  have happ := congrArg (fun φ : MulAut C7 => φ c7gen) h
  simp at happ
  exact c7AutTwo_apply_gen_ne happ

lemma orderOf_c7AutTwo : orderOf c7AutTwo = 3 := by
  have hdvd : orderOf c7AutTwo ∣ 3 := orderOf_dvd_of_pow_eq_one c7AutTwo_pow_three
  have hne : orderOf c7AutTwo ≠ 1 := by
    intro ho
    exact c7AutTwo_ne_one (orderOf_eq_one_iff.mp ho)
  exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hne

/-- The extremal order-63 group as a cyclic prime-power configuration with
`p = 7` and `q = 3`. -/
noncomputable def g63Config : CyclicPrimePowerConfig 7 3 :=
  { alpha := c7AutTwo, alpha_order := orderOf_c7AutTwo }

lemma c7AutTwo_pow_nine : c7AutTwo ^ 9 = 1 := by
  calc
    c7AutTwo ^ 9 = (c7AutTwo ^ 3) ^ 3 := by rw [← pow_mul]
    _ = 1 := by rw [c7AutTwo_pow_three, one_pow]

/-- The additive presentation of the action of `ZMod 9`: the integer `1`
acts by `c7AutTwo`. -/
noncomputable def c9ActionAdditive : ZMod 9 →+ Additive (MulAut C7) :=
  ZMod.lift 9 ⟨zmultiplesHom (Additive (MulAut C7)) (Additive.ofMul c7AutTwo), by
    rw [zmultiplesHom_apply]
    change Additive.ofMul (c7AutTwo ^ 9) = Additive.ofMul 1
    congr 1
    exact c7AutTwo_pow_nine
  ⟩

/-- The action of `C9` on `C7`: the standard generator acts by squaring. -/
noncomputable def c9Action : C9 →* MulAut C7 :=
  AddMonoidHom.toMultiplicativeLeft c9ActionAdditive

lemma c9Action_gen : c9Action c9gen = c7AutTwo := by
  rw [c9Action, c9gen]
  change Additive.toMul (c9ActionAdditive ((1 : ℤ) : ZMod 9)) = c7AutTwo
  rw [c9ActionAdditive, ZMod.lift_coe]
  change Additive.toMul ((1 : ℤ) • Additive.ofMul c7AutTwo) = c7AutTwo
  change Additive.toMul (Additive.ofMul (c7AutTwo ^ 1)) = c7AutTwo
  exact pow_one c7AutTwo

lemma zpowers_c9gen : Subgroup.zpowers c9gen = ⊤ := by
  have hcardz : Nat.card (Subgroup.zpowers c9gen) = Nat.card C9 := by
    rw [Nat.card_zpowers, orderOf_c9gen]
    simp [C9]
  exact Subgroup.eq_top_of_card_eq _ hcardz

lemma c9Action_range : c9Action.range = Subgroup.zpowers c7AutTwo := by
  calc
    c9Action.range = Subgroup.map c9Action ⊤ := by
      rw [MonoidHom.range_eq_map]
    _ = Subgroup.map c9Action (Subgroup.zpowers c9gen) := by rw [← zpowers_c9gen]
    _ = Subgroup.zpowers (c9Action c9gen) := MonoidHom.map_zpowers c9Action c9gen
    _ = Subgroup.zpowers c7AutTwo := by rw [c9Action_gen]

/-- The kernel of the action has order `3`. -/
theorem card_c9Action_ker : Nat.card c9Action.ker = 3 := by
  have hcard := Subgroup.card_ker_mul_card_range c9Action
  rw [c9Action_range, Nat.card_zpowers, orderOf_c7AutTwo] at hcard
  have hdomain : Nat.card C9 = 9 := by simp [C9]
  rw [hdomain] at hcard
  omega

/-- The extremal group of order `63`: the semidirect product of the cyclic
group of order `7` by the cyclic group of order `9`, with the standard
generator of the latter acting by squaring. -/
abbrev G63 : Type := C7 ⋊[c9Action] C9


/-- The semidirect product of finite groups is finite; mathlib does not
provide this instance, so it is given here through the pairing equivalence. -/
noncomputable instance fintypeG63 : Fintype G63 :=
  Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := c9Action)).symm

/-- The normal cyclic subgroup of order `7` inside `G63`, encoded as the
kernel of the right projection. -/
noncomputable def P63 : Subgroup G63 := (SemidirectProduct.rightHom (φ := c9Action)).ker

/-- The cyclic complement of order `9` inside `G63`, encoded as the range of
the right inclusion. -/
noncomputable def F63 : Subgroup G63 := (SemidirectProduct.inr (φ := c9Action)).range

instance P63_normal : P63.Normal := by
  dsimp [P63]
  infer_instance

lemma P63_eq_inl_range : P63 = (SemidirectProduct.inl (φ := c9Action)).range := by
  dsimp [P63]
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]

/-- The canonical isomorphism of `C7` with the normal subgroup `P63`. -/
noncomputable def c7EquivP63 : C7 ≃* P63 :=
  (MonoidHom.ofInjective (f := (SemidirectProduct.inl (φ := c9Action)))
    SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr P63_eq_inl_range.symm)

/-- The canonical isomorphism of `C9` with the complement `F63`. -/
noncomputable def c9EquivF63 : C9 ≃* F63 :=
  MonoidHom.ofInjective (f := (SemidirectProduct.inr (φ := c9Action)))
    SemidirectProduct.inr_injective

lemma card_P63 : Nat.card P63 = 7 := by
  have h := Nat.card_congr c7EquivP63.symm.toEquiv
  rw [h]
  simp [C7]

lemma card_F63 : Nat.card F63 = 9 := by
  have h := Nat.card_congr c9EquivF63.symm.toEquiv
  rw [h]
  simp [C9]

instance isCyclic_P63 : IsCyclic P63 :=
  c7EquivP63.isCyclic.mp inferInstance

instance isCyclic_F63 : IsCyclic F63 :=
  c9EquivF63.isCyclic.mp inferInstance

lemma card_G63 : Fintype.card G63 = 63 := by
  have h := Nat.card_congr (SemidirectProduct.equivProd (φ := c9Action))
  rw [Nat.card_prod] at h
  have h7 : Nat.card C7 = 7 := by simp [C7]
  have h9 : Nat.card C9 = 9 := by simp [C9]
  rw [h7, h9] at h
  have hft : Nat.card G63 = Fintype.card G63 := Nat.card_eq_fintype_card
  rw [← hft]
  exact h

lemma isComplement'_P63_F63 : Subgroup.IsComplement' P63 F63 := by
  apply Subgroup.isComplement'_of_coprime
  · rw [card_P63, card_F63]
    have h := card_G63
    rw [Nat.card_eq_fintype_card]
    norm_num [h]
  · rw [card_P63, card_F63]
    norm_num


lemma coe_c9EquivF63 (g : C9) :
    ((c9EquivF63 g : F63) : G63) = SemidirectProduct.inr g := rfl

lemma coe_c7EquivP63 (n : C7) :
    ((c7EquivP63 n : P63) : G63) = SemidirectProduct.inl n := rfl

lemma inr_mul_inl (g : C9) (n : C7) :
    (SemidirectProduct.inr g : G63) * SemidirectProduct.inl n =
      SemidirectProduct.inl (c9Action g n) * SemidirectProduct.inr g := by
  ext <;> simp

lemma inl_mul_inr_mk (n : C7) (g : C9) :
    (SemidirectProduct.inl n : G63) * SemidirectProduct.inr g = ⟨n, g⟩ :=
  (SemidirectProduct.mk_eq_inl_mul_inr g n).symm

/-- Characterisation of the centralising elements of the complement in `G63`:
exactly the kernel of the action. -/
theorem mem_centralizerIn_P63_F63 (g : C9) :
    c9EquivF63 g ∈ centralizerIn P63 F63 ↔ c9Action g = 1 := by
  rw [mem_centralizerIn]
  constructor
  · intro h
    apply DFunLike.ext_iff.mpr
    intro n
    have hx := h (c7EquivP63 n)
    rw [coe_c7EquivP63, coe_c9EquivF63, inr_mul_inl, inl_mul_inr_mk, inl_mul_inr_mk] at hx
    exact (congrArg SemidirectProduct.left hx).symm
  · intro h1 x
    rw [coe_c9EquivF63]
    obtain ⟨n, rfl⟩ := c7EquivP63.surjective x
    rw [coe_c7EquivP63, inr_mul_inl, h1]
    change SemidirectProduct.inl n * SemidirectProduct.inr g =
      SemidirectProduct.inl ((1 : MulAut C7) n) * SemidirectProduct.inr g
    rw [MulAut.one_apply]

/-- The centralizer of `P63` in the complement `F63` is the image of the
action kernel under the canonical isomorphism. -/
theorem centralizerIn_P63_F63_eq_map_ker :
    centralizerIn P63 F63 = c9Action.ker.map c9EquivF63.toMonoidHom := by
  ext x
  obtain ⟨g, rfl⟩ := c9EquivF63.surjective x
  constructor
  · intro h
    rw [Subgroup.mem_map]
    exact ⟨g, (mem_centralizerIn_P63_F63 g).mp h, rfl⟩
  · intro hmem
    rw [Subgroup.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    apply (mem_centralizerIn_P63_F63 g).mpr
    have hyg : y = g := c9EquivF63.injective hyx
    rw [← hyg]
    exact hy

/-- The centralizer of `P63` in `F63` has order `3`. -/
theorem card_centralizerIn_P63_F63 : Nat.card (centralizerIn P63 F63) = 3 := by
  rw [centralizerIn_P63_F63_eq_map_ker]
  rw [Subgroup.card_map_of_injective (f := c9EquivF63.toMonoidHom) (K := c9Action.ker) c9EquivF63.injective]
  exact card_c9Action_ker

/-- The `ψ`-value of the extremal group of order `63`. -/
theorem psi_G63 : psi G63 = 679 := by
  classical
  have hrprime : Nat.Prime 7 := Nat.prime_seven
  have hcomp := isComplement'_P63_F63
  have hcop : (Nat.card P63).Coprime (Nat.card F63) := by
    rw [card_P63, card_F63]
    norm_num
  have hid := psi_eq_of_prime_power_complement (G := G63)
    (P := P63) (F := F63) hrprime (show 0 < 1 from Nat.one_pos)
    (by rw [card_P63, pow_one]) hcomp hcop
  -- psi P63 = psiC 7 = 43
  have hpsiP : psi P63 = 43 := by
    have hcyc : psi P63 = psiC (Fintype.card P63) := psi_of_cyclic P63
    rw [hcyc]
    have hcard : Fintype.card P63 = 7 := by
      rw [← Nat.card_eq_fintype_card, card_P63]
    rw [hcard]
    exact psiC_seven
  -- psi Z = psiC 3 = 7 where Z = centralizer
  have hpsiZ : psi (centralizerIn P63 F63) = 7 := by
    have hcardZ : Fintype.card (centralizerIn P63 F63) = 3 := by
      rw [← Nat.card_eq_fintype_card, card_centralizerIn_P63_F63]
    have hcycZ : IsCyclic (centralizerIn P63 F63) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card card_centralizerIn_P63_F63
    rw [psi_of_cyclic, hcardZ]
    exact psiC_three
  -- psi F63 = psiC 9 = 61
  have hpsiF : psi F63 = 61 := by
    have hcyc : psi F63 = psiC (Fintype.card F63) := psi_of_cyclic F63
    rw [hcyc]
    have hcard : Fintype.card F63 = 9 := by
      rw [← Nat.card_eq_fintype_card, card_F63]
    rw [hcard]
    exact psiC_nine
  -- the noncentral sum
  have hsplit :
      (∑ f ∈ (Finset.univ : Finset F63) with f ∈ centralizerIn P63 F63, orderOf f) +
          (∑ f ∈ (Finset.univ : Finset F63) with f ∉ centralizerIn P63 F63, orderOf f) = psi F63 := by
    simpa [psi] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset F63) (fun f => f ∈ centralizerIn P63 F63) (fun f => orderOf f)
  have hcent :
      (∑ f ∈ (Finset.univ : Finset F63) with f ∈ centralizerIn P63 F63, orderOf f) =
        psi (centralizerIn P63 F63) := by
    have h := sum_orderOf_filter_centralizerIn_eq_psi P63 F63
    have hsumeq :
        (∑ f ∈ (Finset.univ : Finset F63) with f ∈ centralizerIn P63 F63, orderOf f) =
          ∑ f ∈ (Finset.univ : Finset F63) with f ∈ centralizerIn P63 F63, orderOf (f : G63) := by
      refine Finset.sum_congr rfl ?_
      intro f hf
      exact (Subgroup.orderOf_coe f).symm
    rw [hsumeq]
    exact h
  rw [hcent, hpsiZ, hpsiF] at hsplit
  have hnon : (∑ f ∈ (Finset.univ : Finset F63) with f ∉ centralizerIn P63 F63, orderOf f) = 54 := by
    omega
  rw [hpsiP, hpsiZ, hnon] at hid
  have hcardP7 : Fintype.card P63 = 7 := by
    rw [← Nat.card_eq_fintype_card, card_P63]
  rw [hcardP7] at hid
  exact hid

/-- The normalised sum of element orders of the extremal group attains the
bound `679/2623`. -/
theorem psiRatio_G63 : psiRatio G63 = 679 / 2623 := by
  change psiRatio g63Config.group = 679 / 2623
  have hf := g63Config.psiRatio_group_formula Nat.prime_seven Nat.prime_three (by norm_num)
  rw [hf]
  norm_num [u, psiC_three, psiC_seven, psiC_nine]


/-- The extremal group is not nilpotent: its elements of coprime order `7`
and `9` do not commute, since the action is nontrivial. -/
theorem not_nilpotent_G63 : ¬ Group.IsNilpotent G63 := by
  intro hn
  have : Group.IsNilpotent G63 := hn
  have hx : orderOf (SemidirectProduct.inl c7gen : G63) = 7 := by
    rw [orderOf_injective _ SemidirectProduct.inl_injective]
    exact orderOf_c7gen
  have hy : orderOf (SemidirectProduct.inr c9gen : G63) = 9 := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_c9gen
  have hcop : (orderOf (SemidirectProduct.inl c7gen : G63)).Coprime
      (orderOf (SemidirectProduct.inr c9gen : G63)) := by
    rw [hx, hy]
    norm_num
  have hcomm : Commute (SemidirectProduct.inl c7gen : G63)
      (SemidirectProduct.inr c9gen : G63) :=
    Group.IsNilpotent.commute_of_orderOf_coprime hcop
  have key : (SemidirectProduct.inl c7gen : G63) * SemidirectProduct.inr c9gen =
      (SemidirectProduct.inr c9gen : G63) * SemidirectProduct.inl c7gen := hcomm
  rw [inr_mul_inl, inl_mul_inr_mk, inl_mul_inr_mk] at key
  have hleft := congrArg SemidirectProduct.left key
  change c7gen = c7AutTwo c7gen at hleft
  exact c7AutTwo_apply_gen_ne hleft.symm


/-- The sum of element orders of a direct product of coprime-order groups is
the product of the sums. -/
theorem psi_prod_of_coprime (A B : Type*) [Group A] [Fintype A] [Group B] [Fintype B]
    (hcop : (Fintype.card A).Coprime (Fintype.card B)) :
    psi (A × B) = psi A * psi B := by
  classical
  have hord : ∀ a : A, ∀ b : B, orderOf (a, b) = orderOf a * orderOf b := by
    intro a b
    rw [Prod.orderOf_mk]
    apply Nat.Coprime.lcm_eq_mul
    exact (hcop.coprime_dvd_left (orderOf_dvd_card (x := a))).coprime_dvd_right
      (orderOf_dvd_card (x := b))
  calc
    psi (A × B) = ∑ p : A × B, orderOf p := rfl
    _ = ∑ a : A, ∑ b : B, orderOf (a, b) := Fintype.sum_prod_type _
    _ = ∑ a : A, ∑ b : B, orderOf a * orderOf b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hord a b
    _ = (∑ a : A, orderOf a) * ∑ b : B, orderOf b :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = psi A * psi B := rfl

/-- The normalised element-order sum of a direct product of coprime-order
groups is the product of the normalised sums. -/
theorem psiRatio_prod_of_coprime (A B : Type*) [Group A] [Fintype A] [Group B] [Fintype B]
    (hcop : (Fintype.card A).Coprime (Fintype.card B)) :
    psiRatio (A × B) = psiRatio A * psiRatio B := by
  simp only [psiRatio]
  rw [psi_prod_of_coprime A B hcop, Fintype.card_prod A B, psiC_mul_coprime hcop]
  push_cast
  rw [div_mul_div_comm]

/-- The normalised element-order sum of a nontrivial cyclic group is `1`. -/
theorem psiRatio_of_cyclic (H : Type*) [Group H] [Fintype H] [IsCyclic H] :
    psiRatio H = 1 := by
  have hd : (psiC (Fintype.card H) : ℚ) ≠ 0 := by
    exact_mod_cast (psiC_pos Fintype.card_ne_zero).ne'
  rw [psiRatio, psi_of_cyclic H]
  exact div_self hd

/-- **E4.** Coprime cyclic factors do not change the normalised sum, so every
group `G63 × C_m` with `gcd(m, 63) = 1` attains the bound. -/
theorem psiRatio_G63_prod (m : ℕ) [NeZero m] (hcop : m.Coprime 63) :
    psiRatio (G63 × Multiplicative (ZMod m)) = 679 / 2623 := by
  have hcop' : (Fintype.card G63).Coprime (Fintype.card (Multiplicative (ZMod m))) := by
    rw [card_G63]
    have hmcard : Fintype.card (Multiplicative (ZMod m)) = m := by
      simp [ZMod.card]
    rw [hmcard]
    exact hcop.symm
  rw [psiRatio_prod_of_coprime _ _ hcop', psiRatio_G63, psiRatio_of_cyclic, mul_one]


/-- **E4, second part.** For odd `m` coprime to `63`, the product group
`G63 × C_m` satisfies every hypothesis of `ResidualQ2Statement`. -/
theorem residual_hypotheses_G63_prod (m : ℕ) [NeZero m] (_hcop : m.Coprime 63)
    (hodd : Odd m) :
    ¬ 2 ∣ Fintype.card (G63 × Multiplicative (ZMod m)) ∧
      (Fintype.card (G63 × Multiplicative (ZMod m))).minFac = 3 ∧
      9 ∣ Fintype.card (G63 × Multiplicative (ZMod m)) ∧
      ¬ Group.IsNilpotent (G63 × Multiplicative (ZMod m)) := by
  have hmcard : Fintype.card (Multiplicative (ZMod m)) = m := by
    simp [ZMod.card]
  have hcard : Fintype.card (G63 × Multiplicative (ZMod m)) = 63 * m := by
    rw [Fintype.card_prod, card_G63, hmcard]
  have hodd63m : Odd (63 * m) := (show Odd 63 from ⟨31, by norm_num⟩).mul hodd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcard]
    exact hodd63m.not_two_dvd_nat
  · rw [hcard]
    have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hne1 : 63 * m ≠ 1 := by
      have : 63 ≤ 63 * m := Nat.le_mul_of_pos_right 63 hmpos
      omega
    have hmfprime : ((63 * m).minFac).Prime := Nat.minFac_prime hne1
    have hmfne2 : (63 * m).minFac ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ 63 * m := by
        rw [← h2]
        exact Nat.minFac_dvd _
      exact hodd63m.not_two_dvd_nat h2dvd
    have hlower : 3 ≤ (63 * m).minFac := by
      have h2le : 2 ≤ (63 * m).minFac := hmfprime.two_le
      omega
    have h3dvd : 3 ∣ 63 * m := dvd_trans (by norm_num) (Nat.dvd_mul_right 63 m)
    have hupper : (63 * m).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3dvd
    exact le_antisymm hupper hlower
  · rw [hcard]
    exact dvd_trans (by norm_num : 9 ∣ 63) (Nat.dvd_mul_right 63 m)
  · intro hnnil
    have : Group.IsNilpotent G63 :=
      Group.nilpotent_of_surjective (MonoidHom.fst G63 (Multiplicative (ZMod m)))
        Prod.fst_surjective
    exact not_nilpotent_G63 this


lemma c7gen_pow_val (x : C7) : x = c7gen ^ x.toAdd.val := by
  rw [c7gen, ← ofAdd_nsmul x.toAdd.val (1 : ZMod 7), nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val]
  exact (ofAdd_toAdd x).symm

lemma c9gen_pow_val (x : C9) : x = c9gen ^ x.toAdd.val := by
  rw [c9gen, ← ofAdd_nsmul x.toAdd.val (1 : ZMod 9), nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val]
  exact (ofAdd_toAdd x).symm

lemma hom_c9_ext {M : Type*} [Monoid M] {f g : C9 →* M} (h : f c9gen = g c9gen) :
    f = g := by
  apply MonoidHom.ext
  intro x
  rw [c9gen_pow_val x, map_pow, map_pow, h]

lemma mulAut_c7_ext {α β : MulAut C7} (h : α c7gen = β c7gen) : α = β := by
  apply DFunLike.ext
  intro x
  rw [c7gen_pow_val x, map_pow, map_pow, h]

lemma cube_eq_one_mod_seven (t : ℕ) (ht : t < 7) (h : t ^ 3 ≡ 1 [MOD 7]) :
    t = 1 ∨ t = 2 ∨ t = 4 := by
  interval_cases t <;> simp_all [Nat.ModEq]



/-- An automorphism of `C7` of order `3` is either the squaring automorphism
or its square. -/
theorem mulAut_c7_orderOf_three (α : MulAut C7) (hord : orderOf α = 3) :
    α = c7AutTwo ∨ α = c7AutTwo ^ 2 := by
  have h3 : α ^ 3 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one α
  have hne : α ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    norm_num at hord
  -- represent the value at the generator
  set t := (α c7gen).toAdd.val with ht
  have htlt : t < 7 := ZMod.val_lt _
  have e1 : α c7gen = c7gen ^ t := c7gen_pow_val (α c7gen)
  have hgen : (α ^ 3) c7gen = c7gen := by
    rw [h3]
    rfl
  -- compute α^3 at the generator
  have e2 : (α ^ 2) c7gen = c7gen ^ (t ^ 2) := by
    have hs : (α ^ 2) c7gen = α (α c7gen) := by
      rw [pow_two, MulAut.mul_apply]
    rw [hs, e1, map_pow, e1, ← pow_mul, show t * t = t ^ 2 from (pow_two t).symm]
  have e3 : (α ^ 3) c7gen = c7gen ^ (t ^ 3) := by
    have hs : (α ^ 3) c7gen = (α ^ 2) (α c7gen) := by
      rw [pow_succ, MulAut.mul_apply]
    rw [hs, e1, map_pow, e2, ← pow_mul, show t ^ 2 * t = t ^ 3 from (pow_succ t 2).symm]
  -- congruence at exponent level
  have heq1 : c7gen ^ (t ^ 3) = c7gen ^ 1 :=
    e3.symm.trans (by rw [hgen, pow_one])
  have hmod : t ^ 3 ≡ 1 [MOD 7] := by
    have h := (pow_eq_pow_iff_modEq (x := c7gen) (n := t ^ 3) (m := 1)).mp heq1
    rwa [orderOf_c7gen] at h
  have hcases := cube_eq_one_mod_seven t htlt hmod
  -- exclude t = 1
  have hne1 : t ≠ 1 := by
    intro ht1
    have hαgen : α c7gen = c7gen := by
      rw [e1, ht1, pow_one]
    have hα1 : α = 1 := by
      apply mulAut_c7_ext (β := 1)
      rw [hαgen]
      rfl
    exact hne hα1
  rcases hcases with h1 | h2 | h4
  · exact absurd h1 hne1
  · left
    apply mulAut_c7_ext
    rw [e1, h2]
    exact (c7AutTwo_apply c7gen).symm
  · right
    apply mulAut_c7_ext
    rw [e1, h4]
    have hcomp : (c7AutTwo ^ 2) c7gen = (c7gen ^ 2) ^ 2 := by
      rw [pow_two, MulAut.mul_apply, c7AutTwo_apply, c7AutTwo_apply]
    rw [hcomp, ← pow_mul]



/-- The range of a hom out of `C9` is the zpowers of the generator image. -/
lemma range_eq_zpowers_apply {M : Type*} [Group M] (φ : C9 →* M) :
    φ.range = Subgroup.zpowers (φ c9gen) := by
  calc
    φ.range = Subgroup.map φ ⊤ := by rw [MonoidHom.range_eq_map]
    _ = Subgroup.map φ (Subgroup.zpowers c9gen) := by rw [← zpowers_c9gen]
    _ = Subgroup.zpowers (φ c9gen) := MonoidHom.map_zpowers φ c9gen

/-- If the kernel of an action `C9 →* MulAut C7` has order `3`, the generator
acts as an automorphism of order `3`. -/
lemma orderOf_apply_c9gen_of_card_ker (φ : C9 →* MulAut C7)
    (hker : Nat.card φ.ker = 3) :
    orderOf (φ c9gen) = 3 := by
  have hcard := Subgroup.card_ker_mul_card_range φ
  rw [range_eq_zpowers_apply, Nat.card_zpowers] at hcard
  have hdomain : Nat.card C9 = 9 := by simp [C9]
  rw [hdomain, hker] at hcard
  omega

/-- The inversion automorphism of `C9`, coming from negation on `ZMod 9`. -/
noncomputable def c9inv : C9 ≃* C9 :=
  AddEquiv.toMultiplicative (AddEquiv.neg (ZMod 9))

lemma c9inv_apply_gen : c9inv c9gen = c9gen⁻¹ := by
  rw [c9inv, c9gen]
  change Multiplicative.ofAdd ((AddEquiv.neg (ZMod 9)) 1) = _
  rw [AddEquiv.neg_apply, ← ofAdd_neg]

lemma c7AutTwo_inv : c7AutTwo⁻¹ = c7AutTwo ^ 2 := by
  have h : c7AutTwo ^ 2 * c7AutTwo = 1 := by
    rw [← pow_succ]
    exact c7AutTwo_pow_three
  exact inv_eq_of_mul_eq_one_right h



/-- **Uniqueness of the extremal action**: any semidirect product of `C7` by
`C9` acting with kernel of order `3` is isomorphic to `G63`. The two order-`3`
automorphisms of `C7` give isomorphic semidirect products because they are
interchanged by inversion of the acting group. -/
theorem semidirect_63_unique (φ : C9 →* MulAut C7) (hker : Nat.card φ.ker = 3) :
    Nonempty ((C7 ⋊[φ] C9) ≃* G63) := by
  have hord : orderOf (φ c9gen) = 3 := orderOf_apply_c9gen_of_card_ker φ hker
  rcases mulAut_c7_orderOf_three (φ c9gen) hord with h1 | h2
  · have hφ : φ = c9Action := hom_c9_ext (by rw [h1, c9Action_gen])
    subst hφ
    exact ⟨MulEquiv.refl _⟩
  · have hφ : φ = c9Action.comp c9inv := by
      apply hom_c9_ext
      rw [h2]
      change c7AutTwo ^ 2 = c9Action (c9inv c9gen)
      rw [c9inv_apply_gen, map_inv, c9Action_gen, ← c7AutTwo_inv]
    subst hφ
    have hcompat : ∀ g : C9, ((c9Action.comp c9inv) g).trans (MulEquiv.refl C7)
        = (MulEquiv.refl C7).trans (c9Action (c9inv g)) := by
      intro g
      rfl
    exact ⟨SemidirectProduct.congr (MulEquiv.refl C7) c9inv hcompat⟩

end PsiQ2
