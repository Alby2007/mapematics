import PsiQ2.Parametric.ExtremalConstruction

/-!
# Faithful prime-prime extremal configurations

This module constructs the groups `C_p ⋊ C_ell` in which a generator of
`C_ell` acts by an automorphism of order exactly `ell`.  The action is
faithful, the central complement centralizer is trivial, and the exact
`psiRatio` formula follows from the parametric centralizer-ratio theorem.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- An action of `C_n` on `C_p` sending the standard generator to a prescribed
power-bounded automorphism. -/
noncomputable def cyclicAutActionAdditive {p n : ℕ}
    (alpha : MulAut (cyclicZMod p)) (hpow : alpha ^ n = 1) :
    ZMod n →+ Additive (MulAut (cyclicZMod p)) :=
  ZMod.lift n ⟨zmultiplesHom (Additive (MulAut (cyclicZMod p)))
    (Additive.ofMul alpha), by
      rw [zmultiplesHom_apply]
      change Additive.ofMul (alpha ^ n) = Additive.ofMul 1
      congr 1
    ⟩

noncomputable def cyclicAutAction {p n : ℕ}
    (alpha : MulAut (cyclicZMod p)) (hpow : alpha ^ n = 1) :
    cyclicZMod n →* MulAut (cyclicZMod p) :=
  AddMonoidHom.toMultiplicativeLeft (cyclicAutActionAdditive alpha hpow)

lemma cyclicAutAction_gen {p n : ℕ}
    (alpha : MulAut (cyclicZMod p)) (hpow : alpha ^ n = 1) (hn : n ≠ 0) :
    cyclicAutAction alpha hpow (cyclicZModGen n) = alpha := by
  rw [cyclicAutAction, cyclicZModGen]
  rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp]
  change Additive.toMul ((cyclicAutActionAdditive alpha hpow) ((1 : ℤ) : ZMod n)) = alpha
  rw [cyclicAutActionAdditive, ZMod.lift_coe]
  change Additive.toMul ((1 : ℤ) • Additive.ofMul alpha) = alpha
  change Additive.toMul (Additive.ofMul (alpha ^ 1)) = alpha
  exact pow_one alpha

lemma cyclicAutAction_range {p n ℓ : ℕ} (hn : n ≠ 0)
    (alpha : MulAut (cyclicZMod p)) (hpow : alpha ^ n = 1)
    (horder : orderOf alpha = ℓ) :
    (cyclicAutAction alpha hpow).range = Subgroup.zpowers alpha := by
  calc
    (cyclicAutAction alpha hpow).range =
        Subgroup.map (cyclicAutAction alpha hpow) ⊤ := by
      rw [MonoidHom.range_eq_map]
    _ = Subgroup.map (cyclicAutAction alpha hpow)
        (Subgroup.zpowers (cyclicZModGen n)) := by rw [← zpowers_cyclicZModGen _ hn]
    _ = Subgroup.zpowers (cyclicAutAction alpha hpow (cyclicZModGen n)) :=
      MonoidHom.map_zpowers _ _
    _ = Subgroup.zpowers alpha := by rw [cyclicAutAction_gen alpha hpow hn]

theorem card_cyclicAutAction_ker {p n ℓ : ℕ} (hn : n ≠ 0) (hℓ : ℓ.Prime)
    (alpha : MulAut (cyclicZMod p)) (hpow : alpha ^ n = 1)
    (horder : orderOf alpha = ℓ) :
    Nat.card (cyclicAutAction alpha hpow).ker = n / ℓ := by
  have hcard := Subgroup.card_ker_mul_card_range (cyclicAutAction alpha hpow)
  rw [cyclicAutAction_range hn alpha hpow horder, Nat.card_zpowers, horder] at hcard
  have hdomain : Nat.card (cyclicZMod n) = n := Nat.card_zmod n
  rw [hdomain] at hcard
  have hcard' : ℓ * Nat.card (cyclicAutAction alpha hpow).ker = n := by
    rw [mul_comm]
    exact hcard
  exact Nat.eq_div_of_mul_eq_right hℓ.ne_zero hcard'

/-- A faithful prime-prime action: an automorphism of `C_p` of exact prime
order `ell`. -/
structure PrimePrimeConfig (ell p : ℕ) where
  alpha : MulAut (cyclicZMod p)
  alpha_order : orderOf alpha = ell

namespace PrimePrimeConfig

variable {ell p : ℕ} (E : PrimePrimeConfig ell p)

lemma alpha_pow_ell : E.alpha ^ ell = 1 := by
  have h := pow_orderOf_eq_one E.alpha
  rwa [E.alpha_order] at h

/-- The faithful action of `C_ell` on `C_p`. -/
noncomputable def action : cyclicZMod ell →* MulAut (cyclicZMod p) :=
  cyclicAutAction E.alpha E.alpha_pow_ell

/-- The semidirect product `C_p ⋊ C_ell`. -/
abbrev group : Type := cyclicZMod p ⋊[E.action] cyclicZMod ell

noncomputable instance fintypeGroup [NeZero p] [NeZero ell] : Fintype E.group :=
  Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := E.action)).symm

noncomputable def P : Subgroup E.group := (SemidirectProduct.rightHom (φ := E.action)).ker

noncomputable def F : Subgroup E.group := (SemidirectProduct.inr (φ := E.action)).range

instance P_normal : E.P.Normal := by
  dsimp [P]
  infer_instance

lemma P_eq_inl_range : E.P = (SemidirectProduct.inl (φ := E.action)).range := by
  dsimp [P]
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]

noncomputable def cpEquivP : cyclicZMod p ≃* E.P :=
  (MonoidHom.ofInjective (f := (SemidirectProduct.inl (φ := E.action)))
    SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr E.P_eq_inl_range.symm)

noncomputable def clEquivF : cyclicZMod ell ≃* E.F :=
  MonoidHom.ofInjective (f := (SemidirectProduct.inr (φ := E.action)))
    SemidirectProduct.inr_injective

lemma card_P [NeZero p] : Nat.card E.P = p := by
  have h := Nat.card_congr E.cpEquivP.symm.toEquiv
  rw [h]
  exact natCard_cyclicZMod p

lemma card_F [NeZero ell] : Nat.card E.F = ell := by
  have h := Nat.card_congr E.clEquivF.symm.toEquiv
  rw [h]
  exact natCard_cyclicZMod ell

instance isCyclic_P : IsCyclic E.P :=
  E.cpEquivP.isCyclic.mp inferInstance

instance isCyclic_F : IsCyclic E.F :=
  E.clEquivF.isCyclic.mp inferInstance

lemma card_group [NeZero p] [NeZero ell] : Fintype.card E.group = p * ell := by
  have h := Nat.card_congr (SemidirectProduct.equivProd (φ := E.action))
  rw [Nat.card_prod, natCard_cyclicZMod, natCard_cyclicZMod] at h
  have hft : Nat.card E.group = Fintype.card E.group := Nat.card_eq_fintype_card
  rw [← hft]
  exact h

lemma coprime_card_P_F [NeZero p] [NeZero ell]
    (hp : p.Prime) (hl : ell.Prime) (hne : p ≠ ell) :
    (Nat.card E.P).Coprime (Nat.card E.F) := by
  rw [E.card_P, E.card_F]
  exact Nat.coprime_primes hp hl |>.mpr hne

lemma isComplement'_P_F [NeZero p] [NeZero ell]
    (hp : p.Prime) (hl : ell.Prime) (hne : p ≠ ell) :
    Subgroup.IsComplement' E.P E.F := by
  apply Subgroup.isComplement'_of_coprime
  · rw [E.card_P, E.card_F, Nat.card_eq_fintype_card, E.card_group]
  · exact E.coprime_card_P_F hp hl hne

lemma coe_clEquivF (g : cyclicZMod ell) :
    ((E.clEquivF g : E.F) : E.group) = SemidirectProduct.inr g := rfl

lemma coe_cpEquivP (n : cyclicZMod p) :
    ((E.cpEquivP n : E.P) : E.group) = SemidirectProduct.inl n := rfl

lemma inr_mul_inl (g : cyclicZMod ell) (n : cyclicZMod p) :
    (SemidirectProduct.inr g : E.group) * SemidirectProduct.inl n =
      SemidirectProduct.inl (E.action g n) * SemidirectProduct.inr g := by
  ext <;> simp

lemma inl_mul_inr_mk (n : cyclicZMod p) (g : cyclicZMod ell) :
    (SemidirectProduct.inl n : E.group) * SemidirectProduct.inr g = ⟨n, g⟩ :=
  (SemidirectProduct.mk_eq_inl_mul_inr g n).symm

theorem mem_centralizerIn_P_F [NeZero p] [NeZero ell] (g : cyclicZMod ell) :
    E.clEquivF g ∈ centralizerIn E.P E.F ↔ E.action g = 1 := by
  rw [mem_centralizerIn]
  constructor
  · intro h
    apply DFunLike.ext_iff.mpr
    intro n
    have hx := h (E.cpEquivP n)
    rw [E.coe_cpEquivP, E.coe_clEquivF, E.inr_mul_inl, E.inl_mul_inr_mk, E.inl_mul_inr_mk] at hx
    exact (congrArg SemidirectProduct.left hx).symm
  · intro h1 x
    rw [E.coe_clEquivF]
    obtain ⟨n, rfl⟩ := E.cpEquivP.surjective x
    rw [E.coe_cpEquivP, E.inr_mul_inl, h1]
    change SemidirectProduct.inl n * SemidirectProduct.inr g =
      SemidirectProduct.inl ((1 : MulAut (cyclicZMod p)) n) * SemidirectProduct.inr g
    rw [MulAut.one_apply]

theorem centralizerIn_P_F_eq_map_ker [NeZero p] [NeZero ell] :
    centralizerIn E.P E.F = E.action.ker.map E.clEquivF.toMonoidHom := by
  ext x
  obtain ⟨g, rfl⟩ := E.clEquivF.surjective x
  constructor
  · intro h
    rw [Subgroup.mem_map]
    exact ⟨g, (E.mem_centralizerIn_P_F g).mp h, rfl⟩
  · intro hmem
    rw [Subgroup.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    apply (E.mem_centralizerIn_P_F g).mpr
    have hyg : y = g := E.clEquivF.injective hyx
    rw [← hyg]
    exact hy

theorem card_centralizerIn_P_F [NeZero p] [NeZero ell] (hl : ell.Prime) :
    Nat.card (centralizerIn E.P E.F) = 1 := by
  rw [E.centralizerIn_P_F_eq_map_ker]
  rw [Subgroup.card_map_of_injective (f := E.clEquivF.toMonoidHom) (K := E.action.ker)
    E.clEquivF.injective]
  change Nat.card (cyclicAutAction E.alpha E.alpha_pow_ell).ker = 1
  have hk := card_cyclicAutAction_ker hl.ne_zero hl E.alpha E.alpha_pow_ell E.alpha_order
  rw [hk]
  exact Nat.div_self hl.pos

end PrimePrimeConfig

namespace PrimePrimeConfig

variable {ell p : ℕ} (E : PrimePrimeConfig ell p)

/-- The exact normalised sum of element orders of the faithful prime-prime
semidirect product. -/
theorem psiRatio_group_formula [NeZero p] [NeZero ell] (E : PrimePrimeConfig ell p)
    (hp : p.Prime) (hl : ell.Prime) (hdiv : ell ∣ p - 1) :
    psiRatio E.group =
      (1 - u p 1) * ((1 : ℚ) / psiC ell) + u p 1 := by
  classical
  have hne : p ≠ ell := prime_ne_of_prime_dvd_pred hp hl hdiv
  have hcomp : Subgroup.IsComplement' E.P E.F := E.isComplement'_P_F hp hl hne
  have hcop : (Nat.card E.P).Coprime (Nat.card E.F) := E.coprime_card_P_F hp hl hne
  have hcardP : Nat.card E.P = p ^ 1 := by
    rw [pow_one]
    exact E.card_P
  have hbase := psiRatio_eq_centralizer_ratio_form (G := E.group) (P := E.P) (F := E.F)
    hp (show 0 < 1 from Nat.one_pos) hcardP hcomp hcop
  have hcardPft : Fintype.card E.P = p := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_P
  have hcardFft : Fintype.card E.F = ell := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_F
  have hcardZnat : Nat.card (centralizerIn E.P E.F) = 1 :=
    E.card_centralizerIn_P_F hl
  have hcardZft : Fintype.card (centralizerIn E.P E.F) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardZnat
  have hcycZ : IsCyclic (centralizerIn E.P E.F) := by
    infer_instance
  letI : IsCyclic (centralizerIn E.P E.F) := hcycZ
  have hpsiZ : psi (centralizerIn E.P E.F) = 1 := by
    rw [psi_of_cyclic (centralizerIn E.P E.F), hcardZft]
    exact psiC_one
  have hpsiF : psi E.F = psiC ell := by
    rw [psi_of_cyclic E.F, hcardFft]
  rw [hcardPft, hcardFft, hpsiZ, hpsiF] at hbase
  have hden : (psiC ell : ℚ) ≠ 0 := by
    have hpos : 0 < psiC ell := psiC_pos hl.ne_zero
    exact_mod_cast hpos.ne'
  rw [div_self hden, mul_one] at hbase
  rw [u, pow_one]
  exact hbase

/-- The faithful prime-prime semidirect product is not nilpotent. -/
theorem not_nilpotent_group [NeZero p] [NeZero ell]
    (hp : p.Prime) (hl : ell.Prime) (hdiv : ell ∣ p - 1) :
    ¬ Group.IsNilpotent E.group := by
  intro hn
  have : Group.IsNilpotent E.group := hn
  have hne : p ≠ ell := prime_ne_of_prime_dvd_pred hp hl hdiv
  have hx : orderOf (SemidirectProduct.inl (cyclicZModGen p) : E.group) = p := by
    rw [orderOf_injective _ SemidirectProduct.inl_injective]
    exact orderOf_cyclicZModGen p
  have hy : orderOf (SemidirectProduct.inr (cyclicZModGen ell) : E.group) = ell := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_cyclicZModGen ell
  have hcoporders : (orderOf (SemidirectProduct.inl (cyclicZModGen p) : E.group)).Coprime
      (orderOf (SemidirectProduct.inr (cyclicZModGen ell) : E.group)) := by
    rw [hx, hy]
    exact Nat.coprime_primes hp hl |>.mpr hne
  have hcomm : Commute (SemidirectProduct.inl (cyclicZModGen p) : E.group)
      (SemidirectProduct.inr (cyclicZModGen ell) : E.group) :=
    Group.IsNilpotent.commute_of_orderOf_coprime hcoporders
  have key : (SemidirectProduct.inl (cyclicZModGen p) : E.group) *
      SemidirectProduct.inr (cyclicZModGen ell) =
      (SemidirectProduct.inr (cyclicZModGen ell) : E.group) *
        SemidirectProduct.inl (cyclicZModGen p) := hcomm
  rw [E.inr_mul_inl, E.inl_mul_inr_mk, E.inl_mul_inr_mk] at key
  have hleft := congrArg SemidirectProduct.left key
  have hgenaction : E.action (cyclicZModGen ell) = E.alpha := by
    apply cyclicAutAction_gen
    exact hl.ne_zero
  change cyclicZModGen p = E.action (cyclicZModGen ell) (cyclicZModGen p) at hleft
  rw [hgenaction] at hleft
  have hfix : E.alpha (cyclicZModGen p) = cyclicZModGen p := hleft.symm
  have haone : E.alpha = 1 := mulAut_eq_one_of_apply_gen_eq_gen E.alpha hfix
  have horderone : orderOf E.alpha = 1 := by
    rw [haone]
    exact orderOf_one
  rw [E.alpha_order] at horderone
  exact hl.ne_one horderone

end PrimePrimeConfig

/-- For primes `ell, p` with `ell ∣ p - 1`, a faithful prime-prime
configuration exists. -/
theorem exists_primePrimeConfig {ell p : ℕ}
    (hp : p.Prime) (hl : ell.Prime) (hdiv : ell ∣ p - 1) :
    Nonempty (PrimePrimeConfig ell p) := by
  classical
  obtain ⟨u, hu⟩ := exists_zmod_unit_orderOf_eq_of_prime_dvd_pred hp hl hdiv
  refine ⟨{ alpha := zmodUnitMulAut u, alpha_order := ?_ }⟩
  rw [orderOf_zmodUnitMulAut, hu]

universe u

/-- The extremal family for the faithful prime-prime shape. -/
def IsPrimePrimeExtremalAt (ell p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ m.Coprime (ell * p) ∧
    ∃ E : PrimePrimeConfig ell p, Nonempty (G ≃* E.group × cyclicZMod m)

namespace PrimePrimeConfig

lemma action_eq_comp_power_aut {ell p : ℕ}
    (hp : p.Prime) (hl : ell.Prime)
    (E₁ E₂ : PrimePrimeConfig ell p) :
    ∃ σ : MulAut (cyclicZMod ell),
      E₁.action = E₂.action.comp σ := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : IsCyclic (MulAut (cyclicZMod p)) := isCyclic_mulAut_cyclicZMod_prime hp
  obtain ⟨i, hi_lt, hi_ne, hpow⟩ :=
    exists_pow_eq_of_orderOf_eq_prime hl E₂.alpha_order E₁.alpha_order
  have hnotdvd : ¬ ell ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi_ne) hi_lt
  have hcopli : ell.Coprime i := hl.coprime_iff_not_dvd.mpr hnotdvd
  have hcardcop : (Nat.card (cyclicZMod ell)).Coprime i := by
    rw [natCard_cyclicZMod]
    exact hcopli
  let σ : MulAut (cyclicZMod ell) := powerAutOfCoprime _ i hcardcop
  refine ⟨σ, ?_⟩
  apply hom_cyclicZMod_ext hl.ne_zero
  calc
    E₁.action (cyclicZModGen ell) = E₁.alpha := by
      apply cyclicAutAction_gen
      exact hl.ne_zero
    _ = E₂.alpha ^ i := hpow.symm
    _ = E₂.action ((cyclicZModGen ell) ^ i) := by
        have hmap := map_pow E₂.action (cyclicZModGen ell) i
        have hgen : E₂.action (cyclicZModGen ell) = E₂.alpha := by
          apply cyclicAutAction_gen
          exact hl.ne_zero
        rw [hgen] at hmap
        exact hmap.symm
    _ = (E₂.action.comp σ) (cyclicZModGen ell) := by
        rfl

/-- Faithful prime-prime configurations with the same `(ell,p)` are
isomorphic. -/
theorem primePrimeConfig_nonempty_mulEquiv {ell p : ℕ}
    (hp : p.Prime) (hl : ell.Prime)
    (E₁ E₂ : PrimePrimeConfig ell p) :
    Nonempty (E₁.group ≃* E₂.group) := by
  obtain ⟨σ, hσ⟩ := action_eq_comp_power_aut hp hl E₁ E₂
  have hcompat : ∀ g : cyclicZMod ell,
      (E₁.action g).trans (MulEquiv.refl (cyclicZMod p)) =
        (MulEquiv.refl (cyclicZMod p)).trans (E₂.action (σ g)) := by
    intro g
    have hpoint : E₁.action g = E₂.action (σ g) := by
      change E₁.action g = (E₂.action.comp σ) g
      rw [hσ]
    rw [hpoint]
    rfl
  exact ⟨SemidirectProduct.congr (MulEquiv.refl (cyclicZMod p)) σ hcompat⟩

end PrimePrimeConfig


lemma orderOf_apply_cyclicZModGen_prime_of_card_ker_one {p ell : ℕ} [NeZero p] [NeZero ell]
    (hl : ell.Prime) (φ : cyclicZMod ell →* MulAut (cyclicZMod p))
    (hker : Nat.card φ.ker = 1) :
    orderOf (φ (cyclicZModGen ell)) = ell := by
  have hcard := Subgroup.card_ker_mul_card_range φ
  rw [range_eq_zpowers_apply_cyclicZModGen hl.ne_zero φ,
    Nat.card_zpowers] at hcard
  have hdomain : Nat.card (cyclicZMod ell) = ell := natCard_cyclicZMod ell
  rw [hker, one_mul] at hcard
  rw [hdomain] at hcard
  exact hcard

/-- Any two faithful actions of `C_ell` on `C_p` give isomorphic semidirect
products. -/
theorem semidirect_primePrime_unique {p ell : ℕ} [NeZero p] [NeZero ell]
    (hp : p.Prime) (hl : ell.Prime)
    (φ ψ : cyclicZMod ell →* MulAut (cyclicZMod p))
    (hkerφ : Nat.card φ.ker = 1) (hkerψ : Nat.card ψ.ker = 1) :
    Nonempty ((cyclicZMod p ⋊[φ] cyclicZMod ell) ≃*
      (cyclicZMod p ⋊[ψ] cyclicZMod ell)) := by
  let alpha : MulAut (cyclicZMod p) := φ (cyclicZModGen ell)
  let beta : MulAut (cyclicZMod p) := ψ (cyclicZModGen ell)
  have halpha : orderOf alpha = ell :=
    orderOf_apply_cyclicZModGen_prime_of_card_ker_one hl φ hkerφ
  have hbeta : orderOf beta = ell :=
    orderOf_apply_cyclicZModGen_prime_of_card_ker_one hl ψ hkerψ
  haveI : IsCyclic (MulAut (cyclicZMod p)) := isCyclic_mulAut_cyclicZMod_prime hp
  obtain ⟨i, hi_lt, hi_ne, hpow⟩ :=
    exists_pow_eq_of_orderOf_eq_prime hl halpha hbeta
  have hnotdvd : ¬ ell ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi_ne) hi_lt
  have hcopli : ell.Coprime i := hl.coprime_iff_not_dvd.mpr hnotdvd
  have hcardcop : (Nat.card (cyclicZMod ell)).Coprime i := by
    rw [natCard_cyclicZMod]
    exact hcopli
  let σ : MulAut (cyclicZMod ell) := powerAutOfCoprime _ i hcardcop
  have hcomp : ψ = φ.comp σ := by
    apply hom_cyclicZMod_ext hl.ne_zero
    calc
      ψ (cyclicZModGen ell) = beta := rfl
      _ = alpha ^ i := hpow.symm
      _ = φ ((cyclicZModGen ell) ^ i) := by
          have hmap := map_pow φ (cyclicZModGen ell) i
          change alpha ^ i = φ ((cyclicZModGen ell) ^ i)
          rw [← hmap]
      _ = (φ.comp σ) (cyclicZModGen ell) := rfl
  have hcompat : ∀ g : cyclicZMod ell,
      (ψ g).trans (MulEquiv.refl (cyclicZMod p)) =
        (MulEquiv.refl (cyclicZMod p)).trans (φ (σ g)) := by
    intro g
    have hpoint : ψ g = φ (σ g) := by
      rw [hcomp]
      rfl
    rw [hpoint]
    rfl
  exact ⟨(SemidirectProduct.congr (MulEquiv.refl (cyclicZMod p)) σ hcompat).symm⟩

/-- Abstract form of prime-prime uniqueness: a semidirect product of cyclic
groups of orders `p` and `ell` with faithful action is isomorphic to the
standard configuration. -/
theorem semidirect_primePrime_unique_of_cyclic {p ell : ℕ}
    (hp : p.Prime) (hl : ell.Prime) (hdiv : ell ∣ p - 1)
    {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    (φ : H →* MulAut N) [IsCyclic N] (hcardN : Nat.card N = p)
    [IsCyclic H] (hcardH : Nat.card H = ell) (hker : Nat.card φ.ker = 1) :
    ∃ E : PrimePrimeConfig ell p,
      Nonempty ((N ⋊[φ] H) ≃* E.group) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero ell := ⟨hl.ne_zero⟩
  obtain ⟨E⟩ := exists_primePrimeConfig hp hl hdiv
  have hcN : Nat.card (cyclicZMod p) = p := natCard_cyclicZMod p
  have hcH : Nat.card (cyclicZMod ell) = ell := natCard_cyclicZMod ell
  let iN : N ≃* cyclicZMod p := mulEquivOfCyclicCardEq (hcardN.trans hcN.symm)
  let iH : H ≃* cyclicZMod ell := mulEquivOfCyclicCardEq (hcardH.trans hcH.symm)
  let φ' : cyclicZMod ell →* MulAut (cyclicZMod p) :=
    (MulAut.congr iN).toMonoidHom.comp (φ.comp iH.symm.toMonoidHom)
  let xH : H := iH.symm (cyclicZModGen ell)
  have hgenH : orderOf xH = ell := by
    rw [MulEquiv.orderOf_eq]
    exact orderOf_cyclicZModGen ell
  have hztop : Subgroup.zpowers xH = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hgenH, hcardH]
  have hrangeph : φ.range = Subgroup.zpowers (φ xH) := by
    rw [MonoidHom.range_eq_map, ← hztop, MonoidHom.map_zpowers]
  have hcardrange : Nat.card φ.range = ell := by
    have hcard := Subgroup.card_ker_mul_card_range φ
    rw [hker, one_mul, hcardH] at hcard
    exact hcard
  have hordq : orderOf (φ xH) = ell := by
    rw [hrangeph, Nat.card_zpowers] at hcardrange
    exact hcardrange
  have hord' : orderOf (φ' (cyclicZModGen ell)) = ell := by
    have hcmp : φ' (cyclicZModGen ell) = (MulAut.congr iN) (φ xH) := by
      simp [φ', xH]
    rw [hcmp]
    exact (MulEquiv.orderOf_eq (MulAut.congr iN) _).trans hordq
  have hker' : Nat.card φ'.ker = 1 := by
    have hcard := Subgroup.card_ker_mul_card_range φ'
    rw [range_eq_zpowers_apply_cyclicZModGen hl.ne_zero φ',
      Nat.card_zpowers, hord', hcH] at hcard
    have hmul : Nat.card φ'.ker * ell = 1 * ell := by
      rw [one_mul]
      exact hcard
    exact Nat.mul_right_cancel hl.pos hmul
  have hkerE : Nat.card E.action.ker = 1 := by
    change Nat.card (cyclicAutAction E.alpha E.alpha_pow_ell).ker = 1
    rw [card_cyclicAutAction_ker hl.ne_zero hl E.alpha E.alpha_pow_ell E.alpha_order]
    exact Nat.div_self hl.pos
  obtain ⟨e⟩ := semidirect_primePrime_unique hp hl φ' E.action hker' hkerE
  exact ⟨E, ⟨(SemidirectProduct.congr' iN iH).trans e⟩⟩

end PsiQ2
