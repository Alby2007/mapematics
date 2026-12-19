import PsiQ2.General.CoprimeActions
import PsiQ2.General.CyclicArithmetic
import PsiQ2.General.SemidirectIdentities
import PsiQ2.General.EqualityTools
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Aut
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Parametric cyclic prime-power extremal construction

For primes `q` and `p` with `q ∣ p - 1`, this module constructs semidirect
products `C_p ⋊ C_{q²}` in which the standard generator of `C_{q²}` acts by an
automorphism of order exactly `q`.  The kernel of the action therefore has
order `q`.  The main results are the exact `psiRatio` formula and the proof
that these groups lie in the `q²` scope.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

lemma exists_zmod_unit_orderOf_eq_of_prime_dvd_pred {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    ∃ u : (ZMod p)ˣ, orderOf u = q := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  have hcardunits : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdivunits : q ∣ Fintype.card (ZMod p)ˣ := by
    rwa [hcardunits]
  have hcount := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) hdivunits
  have hpos : 0 < Finset.card {a : (ZMod p)ˣ | orderOf a = q} := by
    rw [hcount]
    exact Nat.totient_pos.2 hq.pos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩


/-- The automorphism of `Multiplicative (ZMod p)` corresponding to a unit. -/
noncomputable def zmodUnitMulAut {p : ℕ} (u : (ZMod p)ˣ) :
    MulAut (Multiplicative (ZMod p)) :=
  ((MulAutMultiplicative (ZMod p)).trans
    (ZMod.AddAutEquivUnits p).toMultiplicative).symm u

lemma orderOf_zmodUnitMulAut {p : ℕ} (u : (ZMod p)ˣ) :
    orderOf (zmodUnitMulAut u) = orderOf u := by
  unfold zmodUnitMulAut
  exact MulEquiv.orderOf_eq _ u


lemma pow_cyclicZModGen_sq (alpha : MulAut (cyclicZMod p)) {q : ℕ}
    (horder : orderOf alpha = q) : alpha ^ (q ^ 2) = 1 := by
  calc
    alpha ^ (q ^ 2) = alpha ^ (q * q) := by rw [pow_two]
    _ = (alpha ^ q) ^ q := by rw [pow_mul]
    _ = 1 := by
      have hpow : alpha ^ orderOf alpha = 1 := pow_orderOf_eq_one alpha
      rw [horder] at hpow
      rw [hpow, one_pow]

/-- The additive presentation of the action of `ZMod (q²)` on
`cyclicZMod p`: the integer `1` acts by an automorphism of order `q`. -/
noncomputable def cyclicPrimePowerActionAdditive {p q : ℕ}
    (alpha : MulAut (cyclicZMod p)) (horder : orderOf alpha = q) :
    ZMod (q ^ 2) →+ Additive (MulAut (cyclicZMod p)) :=
  ZMod.lift (q ^ 2) ⟨zmultiplesHom (Additive (MulAut (cyclicZMod p)))
    (Additive.ofMul alpha), by
      rw [zmultiplesHom_apply]
      change Additive.ofMul (alpha ^ (q ^ 2)) = Additive.ofMul 1
      congr 1
      exact pow_cyclicZModGen_sq alpha horder
    ⟩

/-- The action of `cyclicZMod (q²)` on `cyclicZMod p` sending the standard
generator to an automorphism of order `q`. -/
noncomputable def cyclicPrimePowerAction {p q : ℕ}
    (alpha : MulAut (cyclicZMod p)) (horder : orderOf alpha = q) :
    cyclicZMod (q ^ 2) →* MulAut (cyclicZMod p) :=
  AddMonoidHom.toMultiplicativeLeft (cyclicPrimePowerActionAdditive alpha horder)

lemma cyclicPrimePowerAction_gen {p q : ℕ}
    (alpha : MulAut (cyclicZMod p)) (horder : orderOf alpha = q) :
    cyclicPrimePowerAction alpha horder (cyclicZModGen (q ^ 2)) = alpha := by
  rw [cyclicPrimePowerAction, cyclicZModGen]
  rw [show (1 : ZMod (q ^ 2)) = ((1 : ℤ) : ZMod (q ^ 2)) by simp]
  change Additive.toMul ((cyclicPrimePowerActionAdditive alpha horder) ((1 : ℤ) : ZMod (q ^ 2))) = alpha
  rw [cyclicPrimePowerActionAdditive, ZMod.lift_coe]
  change Additive.toMul ((1 : ℤ) • Additive.ofMul alpha) = alpha
  change Additive.toMul (Additive.ofMul (alpha ^ 1)) = alpha
  exact pow_one alpha

lemma cyclicPrimePowerAction_range {p q : ℕ} (hq : q.Prime)
    (alpha : MulAut (cyclicZMod p)) (horder : orderOf alpha = q) :
    (cyclicPrimePowerAction alpha horder).range = Subgroup.zpowers alpha := by
  calc
    (cyclicPrimePowerAction alpha horder).range =
        Subgroup.map (cyclicPrimePowerAction alpha horder) ⊤ := by
      rw [MonoidHom.range_eq_map]
    _ = Subgroup.map (cyclicPrimePowerAction alpha horder)
        (Subgroup.zpowers (cyclicZModGen (q ^ 2))) := by rw [← zpowers_cyclicZModGen _ (pow_ne_zero 2 hq.ne_zero)]
    _ = Subgroup.zpowers (cyclicPrimePowerAction alpha horder (cyclicZModGen (q ^ 2))) :=
      MonoidHom.map_zpowers _ _
    _ = Subgroup.zpowers alpha := by rw [cyclicPrimePowerAction_gen]

theorem card_cyclicPrimePowerAction_ker {p q : ℕ} (hq : q.Prime)
    (alpha : MulAut (cyclicZMod p)) (horder : orderOf alpha = q) :
    Nat.card (cyclicPrimePowerAction alpha horder).ker = q := by
  have hcard := Subgroup.card_ker_mul_card_range (cyclicPrimePowerAction alpha horder)
  rw [cyclicPrimePowerAction_range hq alpha horder, Nat.card_zpowers, horder] at hcard
  have hdomain : Nat.card (cyclicZMod (q ^ 2)) = q ^ 2 := Nat.card_zmod (q ^ 2)
  have hmul : Nat.card (cyclicPrimePowerAction alpha horder).ker * q = q * q := by
    calc
      Nat.card (cyclicPrimePowerAction alpha horder).ker * q =
          Nat.card (cyclicZMod (q ^ 2)) := hcard
      _ = q ^ 2 := hdomain
      _ = q * q := by rw [pow_two]
  exact Nat.mul_right_cancel hq.pos hmul


lemma prime_lt_of_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : q ∣ p - 1) : q < p := by
  obtain ⟨k, hk⟩ := hdiv
  have hp2 : 2 ≤ p := hp.two_le
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    have hp1 : p = 1 := by omega
    exact hp.ne_one hp1
  have hqle : q ≤ q * k := Nat.le_mul_of_pos_right q hkpos
  rw [← hk] at hqle
  omega

lemma prime_ne_of_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : q ∣ p - 1) : p ≠ q := by
  exact (prime_lt_of_prime_dvd_pred hp hq hdiv).ne'


lemma mulAut_eq_one_of_apply_gen_eq_gen {p : ℕ} [NeZero p]
    (alpha : MulAut (cyclicZMod p))
    (hfix : alpha (cyclicZModGen p) = cyclicZModGen p) : alpha = 1 := by
  apply DFunLike.ext_iff.mpr
  intro x
  have hxmem : x ∈ Subgroup.zpowers (cyclicZModGen p) := by
    rw [zpowers_cyclicZModGen p (NeZero.ne p)]
    trivial
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxmem
  simp [map_zpow, hfix]


lemma minFac_mul_prime_sq_eq_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) : (p * q ^ 2).minFac = q := by
  have hqdvd : q ∣ p * q ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow_self q (by norm_num : 2 ≠ 0)) p
  have hn1 : p * q ^ 2 ≠ 1 := by
    intro hn1
    rw [hn1] at hqdvd
    exact hq.not_dvd_one hqdvd
  have hmfprime : ((p * q ^ 2).minFac).Prime := Nat.minFac_prime hn1
  have hmfdvd : (p * q ^ 2).minFac ∣ p * q ^ 2 := Nat.minFac_dvd _
  have hle : (p * q ^ 2).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd
  rcases (hmfprime.dvd_mul).mp hmfdvd with hpdiv | hq2div
  · have hmf_eq_p : (p * q ^ 2).minFac = p :=
      (Nat.prime_dvd_prime_iff_eq hmfprime hp).mp hpdiv
    have hp_le_q : p ≤ q := by
      rw [hmf_eq_p] at hle
      exact hle
    exact False.elim ((not_lt_of_ge hp_le_q) hlt)
  · have hqdiv : (p * q ^ 2).minFac ∣ q := hmfprime.dvd_of_dvd_pow hq2div
    exact (Nat.prime_dvd_prime_iff_eq hmfprime hq).mp hqdiv

/-- A cyclic prime-power action of the shape used in the extremal
construction: an automorphism of `C_p` of order exactly `q`. -/
structure CyclicPrimePowerConfig (p q : ℕ) where
  alpha : MulAut (cyclicZMod p)
  alpha_order : orderOf alpha = q

namespace CyclicPrimePowerConfig

variable {p q : ℕ} (E : CyclicPrimePowerConfig p q)

/-- The action of `C_{q²}` on `C_p` determined by the configuration. -/
noncomputable def action : cyclicZMod (q ^ 2) →* MulAut (cyclicZMod p) :=
  cyclicPrimePowerAction E.alpha E.alpha_order

/-- The semidirect product `C_p ⋊ C_{q²}`. -/
abbrev group : Type := cyclicZMod p ⋊[E.action] cyclicZMod (q ^ 2)

/-- The semidirect product of finite groups is finite, encoded through the
pairing equivalence. -/
noncomputable instance fintypeGroup [NeZero p] [NeZero q] : Fintype E.group :=
  Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := E.action)).symm

/-- The normal cyclic `C_p` subgroup, encoded as the kernel of the right
projection. -/
noncomputable def P : Subgroup E.group := (SemidirectProduct.rightHom (φ := E.action)).ker

/-- The cyclic `C_{q²}` complement, encoded as the range of the right
inclusion. -/
noncomputable def F : Subgroup E.group := (SemidirectProduct.inr (φ := E.action)).range

instance P_normal : E.P.Normal := by
  dsimp [P]
  infer_instance

lemma P_eq_inl_range : E.P = (SemidirectProduct.inl (φ := E.action)).range := by
  dsimp [P]
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]

/-- The canonical isomorphism of `cyclicZMod p` with the normal subgroup. -/
noncomputable def cpEquivP : cyclicZMod p ≃* E.P :=
  (MonoidHom.ofInjective (f := (SemidirectProduct.inl (φ := E.action)))
    SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr E.P_eq_inl_range.symm)

/-- The canonical isomorphism of `cyclicZMod (q²)` with the complement. -/
noncomputable def cqEquivF : cyclicZMod (q ^ 2) ≃* E.F :=
  MonoidHom.ofInjective (f := (SemidirectProduct.inr (φ := E.action)))
    SemidirectProduct.inr_injective

lemma card_P [NeZero p] : Nat.card E.P = p := by
  have h := Nat.card_congr E.cpEquivP.symm.toEquiv
  rw [h]
  exact natCard_cyclicZMod p

lemma card_F [NeZero q] : Nat.card E.F = q ^ 2 := by
  have h := Nat.card_congr E.cqEquivF.symm.toEquiv
  rw [h]
  exact natCard_cyclicZMod (q ^ 2)

instance isCyclic_P : IsCyclic E.P :=
  E.cpEquivP.isCyclic.mp inferInstance

instance isCyclic_F : IsCyclic E.F :=
  E.cqEquivF.isCyclic.mp inferInstance

lemma card_group [NeZero p] [NeZero q] : Fintype.card E.group = p * q ^ 2 := by
  have h := Nat.card_congr (SemidirectProduct.equivProd (φ := E.action))
  rw [Nat.card_prod, natCard_cyclicZMod, natCard_cyclicZMod] at h
  have hft : Nat.card E.group = Fintype.card E.group := Nat.card_eq_fintype_card
  rw [← hft]
  exact h

lemma coprime_card_P_F [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (Nat.card E.P).Coprime (Nat.card E.F) := by
  rw [E.card_P, E.card_F]
  exact Nat.Coprime.pow_right 2 (Nat.coprime_primes hp hq |>.mpr hne)

lemma isComplement'_P_F [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Subgroup.IsComplement' E.P E.F := by
  apply Subgroup.isComplement'_of_coprime
  · rw [E.card_P, E.card_F, Nat.card_eq_fintype_card, E.card_group]
  · exact E.coprime_card_P_F hp hq hne

lemma coe_cqEquivF (g : cyclicZMod (q ^ 2)) :
    ((E.cqEquivF g : E.F) : E.group) = SemidirectProduct.inr g := rfl

lemma coe_cpEquivP (n : cyclicZMod p) :
    ((E.cpEquivP n : E.P) : E.group) = SemidirectProduct.inl n := rfl

lemma inr_mul_inl (g : cyclicZMod (q ^ 2)) (n : cyclicZMod p) :
    (SemidirectProduct.inr g : E.group) * SemidirectProduct.inl n =
      SemidirectProduct.inl (E.action g n) * SemidirectProduct.inr g := by
  ext <;> simp

lemma inl_mul_inr_mk (n : cyclicZMod p) (g : cyclicZMod (q ^ 2)) :
    (SemidirectProduct.inl n : E.group) * SemidirectProduct.inr g = ⟨n, g⟩ :=
  (SemidirectProduct.mk_eq_inl_mul_inr g n).symm

/-- Characterisation of the centralising elements of the complement: exactly
the kernel of the action. -/
theorem mem_centralizerIn_P_F [NeZero p] [NeZero q] (g : cyclicZMod (q ^ 2)) :
    E.cqEquivF g ∈ centralizerIn E.P E.F ↔ E.action g = 1 := by
  rw [mem_centralizerIn]
  constructor
  · intro h
    apply DFunLike.ext_iff.mpr
    intro n
    have hx := h (E.cpEquivP n)
    rw [E.coe_cpEquivP, E.coe_cqEquivF, E.inr_mul_inl, E.inl_mul_inr_mk, E.inl_mul_inr_mk] at hx
    exact (congrArg SemidirectProduct.left hx).symm
  · intro h1 x
    rw [E.coe_cqEquivF]
    obtain ⟨n, rfl⟩ := E.cpEquivP.surjective x
    rw [E.coe_cpEquivP, E.inr_mul_inl, h1]
    change SemidirectProduct.inl n * SemidirectProduct.inr g =
      SemidirectProduct.inl ((1 : MulAut (cyclicZMod p)) n) * SemidirectProduct.inr g
    rw [MulAut.one_apply]

/-- The centralizer of the normal `C_p` subgroup in the complement is the
image of the action kernel. -/
theorem centralizerIn_P_F_eq_map_ker [NeZero p] [NeZero q] :
    centralizerIn E.P E.F = E.action.ker.map E.cqEquivF.toMonoidHom := by
  ext x
  obtain ⟨g, rfl⟩ := E.cqEquivF.surjective x
  constructor
  · intro h
    rw [Subgroup.mem_map]
    exact ⟨g, (E.mem_centralizerIn_P_F g).mp h, rfl⟩
  · intro hmem
    rw [Subgroup.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    apply (E.mem_centralizerIn_P_F g).mpr
    have hyg : y = g := E.cqEquivF.injective hyx
    rw [← hyg]
    exact hy

/-- The centralizer in the complement has order exactly `q`. -/
theorem card_centralizerIn_P_F [NeZero p] [NeZero q] (hq : q.Prime) :
    Nat.card (centralizerIn E.P E.F) = q := by
  rw [E.centralizerIn_P_F_eq_map_ker]
  rw [Subgroup.card_map_of_injective (f := E.cqEquivF.toMonoidHom) (K := E.action.ker)
    E.cqEquivF.injective]
  exact card_cyclicPrimePowerAction_ker hq E.alpha E.alpha_order



/-- The extremal semidirect product is not nilpotent: its elements of coprime
order `p` and `q²` do not commute because the action is nontrivial. -/
theorem not_nilpotent_group [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    ¬ Group.IsNilpotent E.group := by
  intro hn
  have : Group.IsNilpotent E.group := hn
  have hne : p ≠ q := prime_ne_of_prime_dvd_pred hp hq hdiv
  have hx : orderOf (SemidirectProduct.inl (cyclicZModGen p) : E.group) = p := by
    rw [orderOf_injective _ SemidirectProduct.inl_injective]
    exact orderOf_cyclicZModGen p
  have hy : orderOf (SemidirectProduct.inr (cyclicZModGen (q ^ 2)) : E.group) = q ^ 2 := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_cyclicZModGen (q ^ 2)
  have hcoporders : (orderOf (SemidirectProduct.inl (cyclicZModGen p) : E.group)).Coprime
      (orderOf (SemidirectProduct.inr (cyclicZModGen (q ^ 2)) : E.group)) := by
    rw [hx, hy]
    exact Nat.Coprime.pow_right 2 (Nat.coprime_primes hp hq |>.mpr hne)
  have hcomm : Commute (SemidirectProduct.inl (cyclicZModGen p) : E.group)
      (SemidirectProduct.inr (cyclicZModGen (q ^ 2)) : E.group) :=
    Group.IsNilpotent.commute_of_orderOf_coprime hcoporders
  have key : (SemidirectProduct.inl (cyclicZModGen p) : E.group) *
      SemidirectProduct.inr (cyclicZModGen (q ^ 2)) =
      (SemidirectProduct.inr (cyclicZModGen (q ^ 2)) : E.group) *
        SemidirectProduct.inl (cyclicZModGen p) := hcomm
  rw [E.inr_mul_inl, E.inl_mul_inr_mk, E.inl_mul_inr_mk] at key
  have hleft := congrArg SemidirectProduct.left key
  have hgenaction : E.action (cyclicZModGen (q ^ 2)) = E.alpha :=
    cyclicPrimePowerAction_gen E.alpha E.alpha_order
  change cyclicZModGen p = E.action (cyclicZModGen (q ^ 2)) (cyclicZModGen p) at hleft
  rw [hgenaction] at hleft
  have hfix : E.alpha (cyclicZModGen p) = cyclicZModGen p := hleft.symm
  have haone : E.alpha = 1 := mulAut_eq_one_of_apply_gen_eq_gen E.alpha hfix
  have horderone : orderOf E.alpha = 1 := by
    rw [haone]
    exact orderOf_one
  rw [E.alpha_order] at horderone
  exact hq.ne_one horderone

/-- The exact normalised sum of element orders of the semidirect extremal
configuration. -/
theorem psiRatio_group_formula [NeZero p] [NeZero q] (E : CyclicPrimePowerConfig p q)
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    psiRatio E.group =
      (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1 := by
  classical
  have hne : p ≠ q := prime_ne_of_prime_dvd_pred hp hq hdiv
  have hcomp : Subgroup.IsComplement' E.P E.F := E.isComplement'_P_F hp hq hne
  have hcop : (Nat.card E.P).Coprime (Nat.card E.F) := E.coprime_card_P_F hp hq hne
  have hcardP : Nat.card E.P = p ^ 1 := by
    rw [pow_one]
    exact E.card_P
  have hbase := psiRatio_eq_centralizer_ratio_form (G := E.group) (P := E.P) (F := E.F)
    hp (show 0 < 1 from Nat.one_pos) hcardP hcomp hcop
  have hcardPft : Fintype.card E.P = p := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_P
  have hcardFft : Fintype.card E.F = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_F
  have hcardZnat : Nat.card (centralizerIn E.P E.F) = q :=
    E.card_centralizerIn_P_F hq
  have hcardZft : Fintype.card (centralizerIn E.P E.F) = q := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardZnat
  have hcycZ : IsCyclic (centralizerIn E.P E.F) := by
    haveI : Fact q.Prime := ⟨hq⟩
    exact isCyclic_of_prime_card hcardZnat
  letI : IsCyclic (centralizerIn E.P E.F) := hcycZ
  have hpsiZ : psi (centralizerIn E.P E.F) = psiC q := by
    rw [psi_of_cyclic (centralizerIn E.P E.F), hcardZft]
  have hpsiF : psi E.F = psiC (q ^ 2) := by
    rw [psi_of_cyclic E.F, hcardFft]
  rw [hcardPft, hcardFft, hpsiZ, hpsiF] at hbase
  have hden : (psiC (q ^ 2) : ℚ) ≠ 0 := by
    have hpos : 0 < psiC (q ^ 2) := psiC_pos (pow_ne_zero 2 hq.ne_zero)
    exact_mod_cast hpos.ne'
  rw [div_self hden, mul_one] at hbase
  rw [u, pow_one]
  exact hbase


/-- The extremal semidirect product lies in the `q²` scope. -/
theorem group_in_scope [NeZero p] [NeZero q] (E : CyclicPrimePowerConfig p q)
    (hp : p.Prime) (hq : q.Prime) (hqodd : q ≠ 2) (hdiv : q ∣ p - 1) :
    ¬ 2 ∣ Fintype.card E.group ∧
      (Fintype.card E.group).minFac = q ∧
      q ^ 2 ∣ Fintype.card E.group ∧
      ¬ Group.IsNilpotent E.group := by
  have hlt : q < p := prime_lt_of_prime_dvd_pred hp hq hdiv
  have hcard : Fintype.card E.group = p * q ^ 2 := E.card_group
  have hq3 : 3 ≤ q := by
    have hq2le : 2 ≤ q := hq.two_le
    omega
  have hpodd : Odd p := by
    apply hp.odd_of_ne_two
    omega
  have hqoddNat : Odd q := hq.odd_of_ne_two hqodd
  refine ⟨?_, ?_, ?_, E.not_nilpotent_group hp hq hdiv⟩
  · rw [hcard]
    exact (hpodd.mul hqoddNat.pow).not_two_dvd_nat
  · rw [hcard]
    exact minFac_mul_prime_sq_eq_of_lt hp hq hlt
  · rw [hcard]
    exact dvd_mul_left (q ^ 2) p


end CyclicPrimePowerConfig

lemma cyclicPrimePowerAction_eq_comp_power_aut {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (alpha beta : MulAut (cyclicZMod p))
    (halpha : orderOf alpha = q) (hbeta : orderOf beta = q) :
    ∃ σ : MulAut (cyclicZMod (q ^ 2)),
      cyclicPrimePowerAction beta hbeta = (cyclicPrimePowerAction alpha halpha).comp σ := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : IsCyclic (MulAut (cyclicZMod p)) := isCyclic_mulAut_cyclicZMod_prime hp
  obtain ⟨i, hi_lt, hi_ne, hpow⟩ :=
    exists_pow_eq_of_orderOf_eq_prime hq halpha hbeta
  have hnotdvd : ¬ q ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi_ne) hi_lt
  have hcopqi : q.Coprime i := hq.coprime_iff_not_dvd.mpr hnotdvd
  have hcopq2i : (q ^ 2).Coprime i := hcopqi.pow_left 2
  have hcardcop : (Nat.card (cyclicZMod (q ^ 2))).Coprime i := by
    rw [natCard_cyclicZMod]
    exact hcopq2i
  let σ : MulAut (cyclicZMod (q ^ 2)) := powerAutOfCoprime _ i hcardcop
  refine ⟨σ, ?_⟩
  apply hom_cyclicZMod_ext (pow_ne_zero 2 hq.ne_zero)
  calc
    cyclicPrimePowerAction beta hbeta (cyclicZModGen (q ^ 2)) = beta :=
      cyclicPrimePowerAction_gen beta hbeta
    _ = alpha ^ i := hpow.symm
    _ = (cyclicPrimePowerAction alpha halpha) ((cyclicZModGen (q ^ 2)) ^ i) := by
        have hmap := map_pow (cyclicPrimePowerAction alpha halpha) (cyclicZModGen (q ^ 2)) i
        rw [cyclicPrimePowerAction_gen] at hmap
        exact hmap.symm
    _ = ((cyclicPrimePowerAction alpha halpha).comp σ) (cyclicZModGen (q ^ 2)) := by
        rfl


/-- Semidirect extremal configurations with the same `(p,q)` are isomorphic:
their order-`q` automorphisms differ by pullback through a power automorphism
of the acting cyclic group. -/
theorem cyclicPrimePowerConfig_nonempty_mulEquiv {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (E₁ E₂ : CyclicPrimePowerConfig p q) :
    Nonempty (E₁.group ≃* E₂.group) := by
  obtain ⟨σ, hσ⟩ := cyclicPrimePowerAction_eq_comp_power_aut hp hq
    E₂.alpha E₁.alpha E₂.alpha_order E₁.alpha_order
  have hcompat : ∀ g : cyclicZMod (q ^ 2),
      (E₁.action g).trans (MulEquiv.refl (cyclicZMod p)) =
        (MulEquiv.refl (cyclicZMod p)).trans (E₂.action (σ g)) := by
    intro g
    have hpoint : E₁.action g = E₂.action (σ g) := by
      change cyclicPrimePowerAction E₁.alpha E₁.alpha_order g =
        ((cyclicPrimePowerAction E₂.alpha E₂.alpha_order).comp σ) g
      rw [hσ]
    rw [hpoint]
    rfl
  exact ⟨SemidirectProduct.congr (MulEquiv.refl (cyclicZMod p)) σ hcompat⟩

/-- For primes `q, p` with `q ∣ p - 1`, an order-`q` automorphism of `C_p`
exists, and hence so does the corresponding extremal configuration. -/
theorem exists_cyclicPrimePowerConfig {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    Nonempty (CyclicPrimePowerConfig p q) := by
  classical
  obtain ⟨u, hu⟩ := exists_zmod_unit_orderOf_eq_of_prime_dvd_pred hp hq hdiv
  refine ⟨{ alpha := zmodUnitMulAut u, alpha_order := ?_ }⟩
  rw [orderOf_zmodUnitMulAut, hu]

/-- A chosen extremal configuration, using the classical existence theorem
for an order-`q` unit modulo `p`. -/
noncomputable def cyclicPrimePowerConfigOfPrimes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    CyclicPrimePowerConfig p q :=
  Classical.choice (exists_cyclicPrimePowerConfig hp hq hdiv)

end PsiQ2
