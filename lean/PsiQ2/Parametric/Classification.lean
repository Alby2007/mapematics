import PsiQ2.Parametric.Bounds
import PsiQ2.Parametric.ExtremalConstruction
import PsiQ2.General.EqualityTools
import Mathlib.Algebra.Ring.Parity

/-!
# Parametric equality classification

This module is the stretch layer of the parametric framework.  Its numerical
input is split into two parts: `Q2Hypotheses q c`, already sufficient for the
upper bound, and `Q2EqualityHypotheses q p c`, containing the additional
purely numerical equality statements needed to identify the unique extremal
configuration `C_p ⋊ C_{q²}`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- Numerical equality input for the parametric equality classification.

Every field is arithmetic.  In the intended use, `p` is the prime for which
`c` is the value of the cyclic prime-power configuration `C_p ⋊ C_{q²}`.
The `u` fields say that the inverse cyclic prime-power ratio is maximised
exactly at `(p,1)`; the `z` fields say that the cyclic centraliser ratio is
maximised exactly in valuation `2` and index `q`.  The `base` field is the
hypothesis bundle already used by the parametric bound. -/
structure Q2EqualityHypotheses (q p : ℕ) (c : ℚ) : Prop where
  base : Q2Hypotheses q c
  p_prime : p.Prime
  q_dvd_p_sub_one : q ∣ p - 1
  c_eq_config : c =
    (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1
  u_max_pos : 0 < u p 1
  u_max_lt_one : u p 1 < 1
  z_max_lt_one : (psiC q : ℚ) / psiC (q ^ 2) < 1
  u_upper : ∀ (r a : ℕ), r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → 0 < a →
    u r a ≤ u p 1
  u_upper_eq : ∀ (r a : ℕ), r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → 0 < a →
    u r a = u p 1 → r = p ∧ a = 1
  z_upper : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    (psiC d : ℚ) / psiC s ≤ (psiC q : ℚ) / psiC (q ^ 2)
  z_upper_eq : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    (psiC d : ℚ) / psiC s = (psiC q : ℚ) / psiC (q ^ 2) →
    s.factorization q = 2 ∧ d * q = s

/-- Numerical equality input for the sharper v2 framework.  It differs from
`Q2EqualityHypotheses` only in the base bound bundle: exceptional case (iii)
is numerical only when the certified prime divisor of `r - 1` is present. -/
structure Q2EqualityHypothesesV2 (q p : ℕ) (c : ℚ) : Prop where
  base : Q2HypothesesV2 q c
  p_prime : p.Prime
  q_dvd_p_sub_one : q ∣ p - 1
  c_eq_config : c =
    (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1
  u_max_pos : 0 < u p 1
  u_max_lt_one : u p 1 < 1
  z_max_lt_one : (psiC q : ℚ) / psiC (q ^ 2) < 1
  u_upper : ∀ (r a : ℕ), r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → 0 < a →
    u r a ≤ u p 1
  u_upper_eq : ∀ (r a : ℕ), r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → 0 < a →
    u r a = u p 1 → r = p ∧ a = 1
  z_upper : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    (psiC d : ℚ) / psiC s ≤ (psiC q : ℚ) / psiC (q ^ 2)
  z_upper_eq : ∀ (s d : ℕ), Odd s → s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    (psiC d : ℚ) / psiC s = (psiC q : ℚ) / psiC (q ^ 2) →
    s.factorization q = 2 ∧ d * q = s

/-- The original equality bundle is stronger than the v2 equality bundle. -/
theorem Q2EqualityHypotheses.toV2 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypotheses q p c) : Q2EqualityHypothesesV2 q p c where
  base := HE.base.toV2
  p_prime := HE.p_prime
  q_dvd_p_sub_one := HE.q_dvd_p_sub_one
  c_eq_config := HE.c_eq_config
  u_max_pos := HE.u_max_pos
  u_max_lt_one := HE.u_max_lt_one
  z_max_lt_one := HE.z_max_lt_one
  u_upper := HE.u_upper
  u_upper_eq := HE.u_upper_eq
  z_upper := HE.z_upper
  z_upper_eq := HE.z_upper_eq

/-- The parametric extremal shape: a cyclic prime-power configuration times a
cyclic factor coprime to `p q`. -/
def IsCyclicPrimePowerExtremal (q : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ (p m : ℕ) (E : CyclicPrimePowerConfig p q),
    p.Prime ∧ q ∣ p - 1 ∧ 0 < m ∧ Nat.Coprime m (p * q) ∧
      Nonempty (G ≃* (E.group × cyclicZMod m))

/-- The extremal shape at a fixed prime `p`.  This auxiliary form keeps the
prime explicit through the induction step before it is repackaged into
`IsCyclicPrimePowerExtremal`. -/
def IsCyclicPrimePowerExtremalAt (q p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ Nat.Coprime m (p * q) ∧
    ∃ E : CyclicPrimePowerConfig p q,
      Nonempty (G ≃* (E.group × cyclicZMod m))

/-- Abstract form of parametric uniqueness: a semidirect product of a cyclic
group of order `p` by a cyclic group of order `q²`, acting with kernel of
order `q`, is isomorphic to the standard extremal configuration. -/
theorem semidirect_cyclicPrimePower_unique_of_cyclic {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1)
    {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    (φ : H →* MulAut N) [IsCyclic N] (hcardN : Nat.card N = p)
    [IsCyclic H] (hcardH : Nat.card H = q ^ 2) (hker : Nat.card φ.ker = q) :
    ∃ E : CyclicPrimePowerConfig p q,
      Nonempty ((N ⋊[φ] H) ≃* E.group) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let E : CyclicPrimePowerConfig p q := cyclicPrimePowerConfigOfPrimes hp hq hdiv
  have hcN : Nat.card (cyclicZMod p) = p := natCard_cyclicZMod p
  have hcH : Nat.card (cyclicZMod (q ^ 2)) = q ^ 2 := natCard_cyclicZMod (q ^ 2)
  let iN : N ≃* cyclicZMod p := mulEquivOfCyclicCardEq (hcardN.trans hcN.symm)
  let iH : H ≃* cyclicZMod (q ^ 2) := mulEquivOfCyclicCardEq (hcardH.trans hcH.symm)
  let φ' : cyclicZMod (q ^ 2) →* MulAut (cyclicZMod p) :=
    (MulAut.congr iN).toMonoidHom.comp (φ.comp iH.symm.toMonoidHom)
  let xH : H := iH.symm (cyclicZModGen (q ^ 2))
  have hgenH : orderOf xH = q ^ 2 := by
    rw [MulEquiv.orderOf_eq]
    exact orderOf_cyclicZModGen (q ^ 2)
  have hztop : Subgroup.zpowers xH = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hgenH, hcardH]
  have hrangeph : φ.range = Subgroup.zpowers (φ xH) := by
    rw [MonoidHom.range_eq_map, ← hztop, MonoidHom.map_zpowers]
  have hcardrange : Nat.card φ.range = q := by
    have hcard := Subgroup.card_ker_mul_card_range φ
    rw [hker, hcardH] at hcard
    have hqpos : 0 < q := hq.pos
    have hmul : q * Nat.card φ.range = q * q := by
      calc
        q * Nat.card φ.range = q ^ 2 := hcard
        _ = q * q := by rw [pow_two]
    exact Nat.mul_left_cancel hqpos hmul
  have hordq : orderOf (φ xH) = q := by
    rw [hrangeph, Nat.card_zpowers] at hcardrange
    exact hcardrange
  have hord' : orderOf (φ' (cyclicZModGen (q ^ 2))) = q := by
    have hcmp : φ' (cyclicZModGen (q ^ 2)) = (MulAut.congr iN) (φ xH) := by
      simp [φ', xH]
    rw [hcmp]
    exact (MulEquiv.orderOf_eq (MulAut.congr iN) _).trans hordq
  have hker' : Nat.card φ'.ker = q := by
    have hcard := Subgroup.card_ker_mul_card_range φ'
    rw [range_eq_zpowers_apply_cyclicZModGen (pow_ne_zero 2 hq.ne_zero) φ',
      Nat.card_zpowers, hord', hcH] at hcard
    have hqpos : 0 < q := hq.pos
    have hmul : Nat.card φ'.ker * q = q * q := by
      calc
        Nat.card φ'.ker * q = q ^ 2 := hcard
        _ = q * q := by rw [pow_two]
    rw [mul_comm (Nat.card φ'.ker) q] at hmul
    exact Nat.mul_left_cancel hqpos hmul
  have hkerE : Nat.card E.action.ker = q :=
    card_cyclicPrimePowerAction_ker hq E.alpha E.alpha_order
  obtain ⟨e⟩ := semidirect_cyclicPrimePower_unique hp hq φ' E.action hker' hkerE
  exact ⟨E, ⟨(SemidirectProduct.congr' iN iH).trans e⟩⟩

/-- The conjugation action of a complement generator has order exactly `q`
when the centraliser has index `q`. -/
theorem orderOf_conjAct_gen_eq_of_index {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] {q : ℕ} (hq : q.Prime)
    (hZq : Nat.card (centralizerIn P F) * q = Nat.card F)
    {y : F} (hy : Subgroup.zpowers y = ⊤) :
    orderOf (conjAct P F y) = q := by
  have hker : (conjAct P F).ker = centralizerIn P F := conjAct_ker_eq_centralizerIn P F
  have hcard := Subgroup.card_ker_mul_card_range (conjAct P F)
  rw [hker] at hcard
  have hZpos : 0 < Nat.card (centralizerIn P F) := Nat.card_pos
  have hrangeq : Nat.card (conjAct P F).range = q := by
    have e1 : Nat.card (centralizerIn P F) * Nat.card (conjAct P F).range =
        Nat.card (centralizerIn P F) * q := by
      rw [hcard, hZq]
    exact Nat.mul_left_cancel hZpos e1
  have hrange : (conjAct P F).range = Subgroup.zpowers (conjAct P F y) := by
    rw [MonoidHom.range_eq_map, ← hy, MonoidHom.map_zpowers]
  rw [hrange, Nat.card_zpowers] at hrangeq
  exact hrangeq


/-- **Parametric extremal assembly in the noncentralising case.** -/
theorem step4b_extremal_param {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {pE q : ℕ} (hpE : pE.Prime) (hq : q.Prime) (hdiv : q ∣ pE - 1)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcardPp : Nat.card P = pE)
    (hcycF : IsCyclic F)
    (hZq : Nat.card (centralizerIn P F) * q = Nat.card F)
    (hfactq : (Nat.card F).factorization q = 2)
    (hq2F : q ^ 2 ∣ Nat.card F) :
    IsCyclicPrimePowerExtremalAt q pE G := by
  classical
  -- ## Cardinality arithmetic for `m`
  have hcardFpos : 0 < Nat.card F := Nat.card_pos
  have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
  have hq2le : q ^ 2 ≤ Nat.card F := Nat.le_of_dvd hcardFpos hq2F
  set m : ℕ := Nat.card F / q ^ 2 with hm
  have hmpos : 0 < m := Nat.div_pos hq2le hq2pos
  have hmne : m ≠ 0 := hmpos.ne'
  have hcardFq2m : Nat.card F = q ^ 2 * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' hq2F).symm
  have hnotq : ¬ q ∣ m := by
    intro hqm
    obtain ⟨t, ht⟩ := hqm
    have hq3dvd : q ^ 3 ∣ Nat.card F := by
      refine ⟨t, ?_⟩
      rw [hcardFq2m, ht]
      ring
    have hle3 : 3 ≤ (Nat.card F).factorization q := by
      have hne : Nat.card F ≠ 0 := by omega
      exact (hq.pow_dvd_iff_le_factorization hne).mp hq3dvd
    omega
  have hcopqm : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hnotq
  have hnotp : ¬ pE ∣ m := by
    intro hpm
    have hpF : pE ∣ Nat.card F := by
      rw [hcardFq2m]
      exact dvd_mul_of_dvd_right hpm (q ^ 2)
    have hcopp : Nat.Coprime pE (Nat.card F) := hcardPp ▸ hcop
    exact (hpE.coprime_iff_not_dvd.mp hcopp) hpF
  have hcopmpq : Nat.Coprime m (pE * q) := by
    have hcopmq : Nat.Coprime m q := hcopqm.symm
    have hcopmp : Nat.Coprime m pE :=
      (hpE.coprime_iff_not_dvd.mpr hnotp).symm
    exact hcopmp.mul_right hcopmq
  refine ⟨m, hmpos, hcopmpq, ?_⟩
  -- ## The cyclic structure of `F`
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycF
  have hordy : orderOf y = q ^ 2 * m := by
    have h1 : orderOf y = Nat.card (Subgroup.zpowers y) := (Nat.card_zpowers y).symm
    rw [hy] at h1
    rw [h1, Subgroup.card_top, hcardFq2m]
  have hordym : orderOf (y ^ m) = q ^ 2 := by
    rw [orderOf_pow' y hmne, hordy]
    have hgcd : Nat.gcd (q ^ 2 * m) m = m :=
      Nat.gcd_eq_right (dvd_mul_left m (q ^ 2))
    rw [hgcd, mul_comm (q ^ 2) m]
    exact Nat.mul_div_cancel_left (q ^ 2) hmpos
  have hordyq2 : orderOf (y ^ (q ^ 2)) = m := by
    rw [orderOf_pow' y (pow_ne_zero 2 hq.ne_zero), hordy]
    have hgcd : Nat.gcd (q ^ 2 * m) (q ^ 2) = q ^ 2 :=
      Nat.gcd_eq_right (dvd_mul_right (q ^ 2) m)
    rw [hgcd, mul_comm (q ^ 2) m]
    exact Nat.mul_div_cancel m hq2pos
  set A' : Subgroup F := Subgroup.zpowers (y ^ m) with hA'
  set B' : Subgroup F := Subgroup.zpowers (y ^ (q ^ 2)) with hB'
  have hcardA' : Nat.card A' = q ^ 2 := by
    rw [hA', Nat.card_zpowers, hordym]
  have hcardB' : Nat.card B' = m := by
    rw [hB', Nat.card_zpowers, hordyq2]
  have hcopq2m : Nat.Coprime (q ^ 2) m := (hcopqm.pow_left 2)
  have hcompAB : Subgroup.IsComplement' A' B' :=
    Subgroup.isComplement'_of_coprime (by rw [hcardA', hcardB', hcardFq2m])
      (by rw [hcardA', hcardB']; exact hcopq2m)
  -- ## The action analysis
  have hordyconj : orderOf (conjAct P F y) = q :=
    orderOf_conjAct_gen_eq_of_index hq hZq hy
  have hyq2triv : conjAct P F (y ^ (q ^ 2)) = 1 := by
    have h1 : conjAct P F (y ^ (q ^ 2)) = (conjAct P F y) ^ (q ^ 2) := map_pow _ _ _
    rw [h1, pow_two, pow_mul]
    have hqeq : (conjAct P F y) ^ q = 1 := by
      have h := pow_orderOf_eq_one (conjAct P F y)
      rw [hordyconj] at h
      exact h
    rw [hqeq, one_pow]
  have hyq2mem : (y ^ (q ^ 2)) ∈ centralizerIn P F :=
    (conjAct_eq_one_iff_mem_centralizerIn (y ^ (q ^ 2))).mp hyq2triv
  have hB'leZ : B' ≤ centralizerIn P F := by
    rw [hB']
    exact Subgroup.zpowers_le.mpr hyq2mem
  let ψ : A' →* MulAut P := (conjAct P F).comp A'.subtype
  let aA : A' := ⟨y ^ m, Subgroup.mem_zpowers (y ^ m)⟩
  have hordaA : orderOf aA = q ^ 2 := by
    rw [← Subgroup.orderOf_coe aA]
    exact hordym
  have hgenA' : Subgroup.zpowers aA = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hordaA, hcardA']
  have hψaA : ψ aA = (conjAct P F y) ^ m := by
    show conjAct P F (aA : F) = (conjAct P F y) ^ m
    exact map_pow _ _ _
  have hordψa : orderOf (ψ aA) = q := by
    rw [hψaA, orderOf_pow' _ hmne, hordyconj]
    have hgcd1 : Nat.gcd q m = 1 := hcopqm
    rw [hgcd1]
    exact Nat.div_one q
  have hkerq : Nat.card ψ.ker = q := by
    have hrange : ψ.range = Subgroup.zpowers (ψ aA) := by
      rw [MonoidHom.range_eq_map, ← hgenA', MonoidHom.map_zpowers]
    have hcard := Subgroup.card_ker_mul_card_range ψ
    rw [hrange, Nat.card_zpowers, hordψa, hcardA'] at hcard
    have hmul : Nat.card ψ.ker * q = q * q := by
      calc
        Nat.card ψ.ker * q = q ^ 2 := hcard
        _ = q * q := by rw [pow_two]
    rw [mul_comm (Nat.card ψ.ker) q] at hmul
    exact Nat.mul_left_cancel hq.pos hmul
  haveI : IsCyclic A' := inferInstance
  haveI : IsCyclic B' := inferInstance
  obtain ⟨E, eE⟩ := semidirect_cyclicPrimePower_unique_of_cyclic hpE hq hdiv ψ
    hcardPp hcardA' hkerq
  -- ## The triple-product homomorphism
  have hcommpb : ∀ (b : B') (p : P), ((b : F) : G) * (p : G) = (p : G) * ((b : F) : G) := by
    intro b p
    have hbZ : (b : F) ∈ centralizerIn P F := hB'leZ b.2
    exact (mem_centralizerIn.mp hbZ p).symm
  have hcommab : ∀ (b : B') (a : A'), ((b : F) : G) * ((a : F) : G) = ((a : F) : G) * ((b : F) : G) := by
    intro b a
    have hF : (b : F) * (a : F) = (a : F) * (b : F) := by
      letI : CommGroup F := IsCyclic.commGroup
      exact mul_comm _ _
    have hmap := congrArg (⇑F.subtype) hF
    simpa using hmap
  let mhom : (P ⋊[ψ] A') × B' →* G :=
    { toFun := fun x => (x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        have hact : ((ψ x.1.2) y.1.1 : G) =
            ((x.1.2 : F) : G) * (y.1.1 : G) * ((x.1.2 : F) : G)⁻¹ :=
          conjAct_apply_coe P F (x.1.2 : F) y.1.1
        simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_left,
          SemidirectProduct.mul_right, Subgroup.coe_mul, map_mul]
        rw [hact]
        calc
          (x.1.1 : G) * (((x.1.2 : F) : G) * (y.1.1 : G) * ((x.1.2 : F) : G)⁻¹) *
                (((x.1.2 : F) : G) * ((y.1.2 : F) : G)) *
              (((x.2 : F) : G) * ((y.2 : F) : G))
              = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) * ((y.1.2 : F) : G) *
                  ((x.2 : F) : G) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) *
                (((y.1.2 : F) : G) * ((x.2 : F) : G)) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) *
                (((x.2 : F) : G) * ((y.1.2 : F) : G)) * ((y.2 : F) : G) := by
                rw [← hcommab x.2 y.1.2]
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) *
                ((y.1.1 : G) * ((x.2 : F) : G)) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) *
                (((x.2 : F) : G) * (y.1.1 : G)) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := by
                rw [← hcommpb x.2 y.1.1]
          _ = ((x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G)) *
                ((y.1.1 : G) * ((y.1.2 : F) : G) * ((y.2 : F) : G)) := by group }
  -- ## Bijectivity of the triple-product map
  have hsurj : Function.Surjective mhom := by
    intro g
    obtain ⟨⟨p, f⟩, hpf⟩ := hcomp.surjective g
    obtain ⟨⟨a, b⟩, hab⟩ := hcompAB.surjective f
    refine ⟨⟨⟨p, a⟩, b⟩, ?_⟩
    show (p : G) * ((a : F) : G) * ((b : F) : G) = g
    have habG : ((a : F) : G) * ((b : F) : G) = (f : G) := by
      have h1 : ((a : F) * (b : F) : F) = f := hab
      have h2 : (((a : F) * (b : F) : F) : G) = ((a : F) : G) * ((b : F) : G) := by
        rw [Subgroup.coe_mul]
      rw [← h2, h1]
    calc
      (p : G) * ((a : F) : G) * ((b : F) : G)
          = (p : G) * (((a : F) : G) * ((b : F) : G)) := by group
      _ = (p : G) * (f : G) := by rw [habG]
      _ = g := hpf
  have hinj : Function.Injective mhom := by
    intro x y hxy
    have hxy1 : (x.1.1 : G) * (((x.1.2 : F) : G) * ((x.2 : F) : G)) =
        (y.1.1 : G) * (((y.1.2 : F) : G) * ((y.2 : F) : G)) := by
      have hx := hxy
      unfold mhom at hx
      simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hx
      calc
        (x.1.1 : G) * (((x.1.2 : F) : G) * ((x.2 : F) : G))
            = (x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G) := by group
        _ = (y.1.1 : G) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := hx
        _ = (y.1.1 : G) * (((y.1.2 : F) : G) * ((y.2 : F) : G)) := by group
    -- fold the products back into `F`
    have hfoldx : ((x.1.2 : F) : G) * ((x.2 : F) : G) =
        (((x.1.2 : F) * (x.2 : F) : F) : G) := by
      rw [← Subgroup.coe_mul]
    have hfoldy : ((y.1.2 : F) : G) * ((y.2 : F) : G) =
        (((y.1.2 : F) * (y.2 : F) : F) : G) := by
      rw [← Subgroup.coe_mul]
    rw [hfoldx, hfoldy] at hxy1
    -- apply the complement uniqueness twice
    have key : (⟨x.1.1, ((x.1.2 : F) * (x.2 : F))⟩ : ↥P × ↥F) =
        ⟨y.1.1, ((y.1.2 : F) * (y.2 : F))⟩ := by
      apply hcomp.injective
      show (x.1.1 : G) * (((x.1.2 : F) * (x.2 : F) : F) : G) =
          (y.1.1 : G) * (((y.1.2 : F) * (y.2 : F) : F) : G)
      exact hxy1
    have hpeq : x.1.1 = y.1.1 := (Prod.ext_iff.mp key).1
    have hfeq : (x.1.2 : F) * (x.2 : F) = (y.1.2 : F) * (y.2 : F) :=
      (Prod.ext_iff.mp key).2
    have keyAB : (⟨x.1.2, x.2⟩ : ↥A' × ↥B') = ⟨y.1.2, y.2⟩ := by
      apply hcompAB.injective
      show ((x.1.2 : F) * (x.2 : F)) = ((y.1.2 : F) * (y.2 : F))
      exact hfeq
    have haeq : x.1.2 = y.1.2 := (Prod.ext_iff.mp keyAB).1
    have hbeq : x.2 = y.2 := (Prod.ext_iff.mp keyAB).2
    apply Prod.ext
    · apply SemidirectProduct.ext
      · exact hpeq
      · exact haeq
    · exact hbeq
  have hbij : Function.Bijective mhom := ⟨hinj, hsurj⟩
  -- ## The final chain of isomorphisms
  have htriple : (P ⋊[ψ] A') × B' ≃* G := MulEquiv.ofBijective mhom hbij
  haveI : NeZero m := ⟨hmne⟩
  have hcardzm : Nat.card (cyclicZMod m) = m := natCard_cyclicZMod m
  have eB : B' ≃* cyclicZMod m :=
    mulEquivOfCyclicCardEq (by rw [hcardB', hcardzm])
  obtain ⟨eE'⟩ := eE
  exact ⟨E, ⟨(htriple.symm.trans (MulEquiv.prodCongr eE' eB))⟩⟩


/-- **Parametric Step 4a equality case.**  In the centralising-complement
configuration, an extremal complement remains extremal after absorbing the
cyclic Sylow factor into the cyclic direct factor. -/
theorem step4a_eq_param {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {q p r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hrprime : r.Prime) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hFext : IsCyclicPrimePowerExtremalAt q p F) :
    IsCyclicPrimePowerExtremalAt q p G := by
  classical
  obtain ⟨m', hm'pos, hm'cop, E, ⟨eFiso⟩⟩ := hFext
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero m' := ⟨hm'pos.ne'⟩
  have hcardzm' : Nat.card (cyclicZMod m') = m' := natCard_cyclicZMod m'
  have hcardE : Nat.card E.group = p * q ^ 2 := by
    have h := E.card_group
    rw [Nat.card_eq_fintype_card]
    exact h
  have hcardF : Nat.card F = p * q ^ 2 * m' := by
    have h1 : Nat.card F = Nat.card (E.group × cyclicZMod m') :=
      Nat.card_congr eFiso.toEquiv
    rw [h1, Nat.card_prod, hcardzm', hcardE]
  have hrapos : 0 < r ^ a := pow_pos hrprime.pos a
  -- coprimality arithmetic
  have hcopra : Nat.Coprime (r ^ a) (p * q ^ 2 * m') := by
    have h := hcop
    rw [hcard, hcardF] at h
    exact h
  have hpqdvd : p * q ∣ p * q ^ 2 * m' := by
    refine ⟨q * m', ?_⟩
    ring
  have hcoprapq : Nat.Coprime (r ^ a) (p * q) :=
    hcopra.of_dvd_right hpqdvd
  have hcopram' : Nat.Coprime (r ^ a) m' :=
    hcopra.of_dvd_right (dvd_mul_left m' (p * q ^ 2))
  -- the final exponent
  refine ⟨m' * r ^ a, mul_pos hm'pos hrapos, ?_, E, ?_⟩
  · rw [Nat.coprime_mul_iff_left]
    exact ⟨hm'cop, hcoprapq⟩
  · -- the isomorphism chain
    have eG : (P × F) ≃* G := mulEquivProdOfCentralisingComplement hcomp hcentral
    have hcycprod : IsCyclic (cyclicZMod m' × P) := by
      rw [Group.isCyclic_prod_iff]
      refine ⟨inferInstance, inferInstance, ?_⟩
      rw [hcardzm', hcard]
      exact hcopram'.symm
    haveI : NeZero (m' * r ^ a) := ⟨(mul_pos hm'pos hrapos).ne'⟩
    have hcardcp : Nat.card (cyclicZMod m' × P) = m' * r ^ a := by
      rw [Nat.card_prod, hcardzm', hcard]
    have hcardzmcp : Nat.card (cyclicZMod (m' * r ^ a)) = m' * r ^ a :=
      natCard_cyclicZMod (m' * r ^ a)
    have ecp : (cyclicZMod m' × P) ≃* cyclicZMod (m' * r ^ a) :=
      mulEquivOfCyclicCardEq (hcardcp.trans hcardzmcp.symm)
    have chain : G ≃* (E.group × cyclicZMod (m' * r ^ a)) :=
      (((((eG.symm.trans (MulEquiv.prodCongr (MulEquiv.refl P) eFiso)).trans
        (MulEquiv.prodAssoc.symm)).trans
        (MulEquiv.prodCongr MulEquiv.prodComm (MulEquiv.refl _))).trans
        MulEquiv.prodAssoc).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodComm)).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) ecp)
    exact ⟨chain⟩



/-- **Parametric Step 4b equality chain.**  In the noncentralising
configuration, equality to the configuration constant forces the extremal
structure. -/
theorem step4b_eq_param_v2 {q p : ℕ} {c : ℚ} (HE : Q2EqualityHypothesesV2 q p c)
    {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hproper : centralizerIn P F ≠ ⊤)
    (heq : psiRatio G = c) :
    IsCyclicPrimePowerExtremalAt q p G := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hratio : psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
    dsimp [Z]
    exact psiRatio_eq_centralizer_ratio_form (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hcardPpow : Fintype.card P = r ^ a := by
    have hnat : Nat.card P = r ^ a := hcard
    simpa [Nat.card_eq_fintype_card] using hnat
  have hu0 : 0 ≤ (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨ℓ, hℓprime, hℓidx, hℓpred⟩ :=
    exists_prime_dvd_index_centralizerIn_and_dvd_pred
      (P := P) (F := F) hrprime ha hcard hcop hproper
  have hidxdvd : Z.index ∣ Fintype.card F := by
    have h := Z.index_dvd_card
    simpa [Nat.card_eq_fintype_card] using h
  have hℓdvdF : ℓ ∣ Fintype.card F := hℓidx.trans hidxdvd
  have hminFft : (Fintype.card F).minFac = q := by
    simpa [Nat.card_eq_fintype_card] using hminF
  have hqleℓ : q ≤ ℓ := by
    have hm := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvdF
    rw [hminFft] at hm
    exact hm
  have hexpred : ∃ ℓ₀ : ℕ, ℓ₀.Prime ∧ q ≤ ℓ₀ ∧ ℓ₀ ∣ r - 1 :=
    ⟨ℓ, hℓprime, hqleℓ, hℓpred⟩
  have hu : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ u p 1 := by
    have hub := HE.u_upper r a hrprime hqr hexpred ha
    rw [u] at hub
    rwa [← hcardPpow] at hub
  have hz0 : 0 ≤ (psi Z : ℚ) / psiC (Fintype.card F) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFnonneg : (0 : ℚ) ≤ psiC (Fintype.card F) := hdenFpos.le
  have hcycbound : (psi F : ℚ) / psiC (Fintype.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := aaiStatement_proved
    have hAAIQ : (psi F : ℚ) ≤ psiC (Fintype.card F) := by
      exact_mod_cast hAAI
    exact (div_le_one hdenFpos).mpr hAAIQ
  have hzZ : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := by
    have hAAI : psi Z ≤ psiC (Fintype.card Z) := aaiStatement_proved
    have hAAIQ : (psi Z : ℚ) ≤ psiC (Fintype.card Z) := by
      exact_mod_cast hAAI
    exact div_le_div_of_nonneg_right hAAIQ hdenFnonneg
  have hcardZdvd : Fintype.card Z ∣ Fintype.card F := by
    have h := Subgroup.card_subgroup_dvd_card Z
    simpa [Nat.card_eq_fintype_card] using h
  have hcardZne : Fintype.card Z ≠ Fintype.card F := by
    intro heqc
    have hnat : Nat.card Z = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using heqc
    exact hproper (Subgroup.eq_top_of_card_eq Z hnat)
  have hsodd : Odd (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hoddF
  have hq2s : q ^ 2 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using hq2F
  have hzb : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤
      (psiC q : ℚ) / psiC (q ^ 2) :=
    HE.z_upper (Fintype.card F) (Fintype.card Z) hsodd hminFft hq2s hcardZdvd hcardZne
  have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC q : ℚ) / psiC (q ^ 2) := hzZ.trans hzb
  -- the equality forcing
  have heqcorner :
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) =
        (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1 := by
    rw [← hratio, heq]
    exact HE.c_eq_config
  obtain ⟨hueq, hzeq, hceq⟩ := linear_combination_eq_corner hu0 hu hz0 hz hcycbound
    HE.u_max_pos HE.u_max_lt_one HE.z_max_lt_one heqcorner
  -- `u` equality forces `r = p` and `a = 1`
  have hueqra : u r a = u p 1 := by
    rw [u]
    rw [← hcardPpow]
    exact hueq
  obtain ⟨hrp, ha1⟩ := HE.u_upper_eq r a hrprime hqr hexpred ha hueqra
  subst r
  subst a
  have hcardPp : Nat.card P = p := by
    rw [hcard, pow_one]
  -- `c = 1` forces `F` cyclic
  have hpsiFeq : psi F = psiC (Fintype.card F) := by
    have hdenne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
    have h := hceq
    field_simp at h
    have hcast : (psi F : ℚ) = psiC (Fintype.card F) := by linarith
    exact_mod_cast hcast
  have hcycF : IsCyclic F := by
    apply isCyclic_of_psiC_le_psi
    exact hpsiFeq.symm.le
  -- `z` equality sandwich
  have hzCeq : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) =
      (psiC q : ℚ) / psiC (q ^ 2) :=
    le_antisymm hzb (hzeq ▸ hzZ)
  obtain ⟨hfactq, hZq⟩ := HE.z_upper_eq (Fintype.card F) (Fintype.card Z)
    hsodd hminFft hq2s hcardZdvd hcardZne hzCeq
  -- transport to `Nat.card` statements and apply the extremal assembly
  have hfactqnat : (Nat.card F).factorization q = 2 := by
    have h : (Fintype.card F).factorization q = 2 := hfactq
    rwa [Nat.card_eq_fintype_card]
  have hZqnat : Nat.card (centralizerIn P F) * q = Nat.card F := by
    have h : Fintype.card Z * q = Fintype.card F := hZq
    have h2 : Nat.card Z * q = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using h
    dsimp [Z] at h2
    exact h2
  exact step4b_extremal_param HE.p_prime HE.base.q_prime HE.q_dvd_p_sub_one
    hcomp hcop hcardPp hcycF hZqnat hfactqnat hq2F





/-- The shared parametric Step 4 branch in the equality case: a cyclic normal
Sylow `r`-subgroup, its complement, and the centralising/noncentralising
dichotomy, producing the extremal structure. -/
theorem step4_eq_param_v2 {q p : ℕ} {c : ℚ} (HE : Q2EqualityHypothesesV2 q p c)
    {G : Type u} [Group G] [Fintype G]
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (heq : psiRatio G = c)
    (hrec : ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K < Fintype.card G →
      ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
      ¬ Group.IsNilpotent K → psiRatio K = c → IsCyclicPrimePowerExtremalAt q p K) :
    IsCyclicPrimePowerExtremalAt q p G := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, hq2F, hminF⟩ :=
    step4_setup_param (G := G) HE.base.q_prime hqr hrprime hodd hqmin hq2 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F
  · -- Step 4a: the complement centralises `P`; use the recursion on `F`
    have hFnil : ¬ Group.IsNilpotent F :=
      not_nilpotent_of_centralising_complement (G := G) hcomp hcentral hnonnil
    have hoddFf : ¬ 2 ∣ Fintype.card F := by
      intro h2
      have h2nat : 2 ∣ Nat.card F := by
        simpa [Nat.card_eq_fintype_card] using h2
      exact hoddF.not_two_dvd_nat h2nat
    have hq2Ff : q ^ 2 ∣ Fintype.card F := by
      simpa [Nat.card_eq_fintype_card] using hq2F
    have hminFf : (Fintype.card F).minFac = q := by
      simpa [Nat.card_eq_fintype_card] using hminF
    have hcardPpow : Fintype.card P = r ^ a := by
      have hnat : Nat.card P = r ^ a := hcard
      simpa [Nat.card_eq_fintype_card] using hnat
    have hcardPgt1 : 1 < Fintype.card P := by
      rw [hcardPpow]
      exact Nat.one_lt_pow ha.ne' hrprime.one_lt
    have hcardlt : Fintype.card F < Fintype.card G := by
      have hcardGft : Fintype.card G = Fintype.card P * Fintype.card F := by
        have h := hcardG
        repeat rw [Nat.card_eq_fintype_card] at h
        exact h
      rw [hcardGft]
      exact lt_mul_of_one_lt_left Fintype.card_pos hcardPgt1
    have hratioeq : psiRatio G = psiRatio F :=
      psiRatio_eq_of_centralising_complement (P := (P : Subgroup G)) (F := F)
        hrprime ha hcard hcomp hcop hcentral
    have heqF : psiRatio F = c := by
      rw [hratioeq] at heq
      exact heq
    have hFext : IsCyclicPrimePowerExtremalAt q p F :=
      hrec hcardlt hoddFf hminFf hq2Ff hFnil heqF
    exact step4a_eq_param HE.p_prime HE.base.q_prime hrprime ha hcard hcomp hcop hcentral hFext
  · -- Step 4b: the noncentralising case
    push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn (P : Subgroup G) F := by
        rw [htop]
        trivial
      exact hf hfmem
    exact step4b_eq_param_v2 HE hrprime hqr ha hcard hcomp hcop hoddF hq2F hminF hproper heq





/-- The backward direction: groups of the parametric extremal shape attain the
configuration constant. -/
theorem psiRatio_eq_of_isCyclicPrimePowerExtremalAt_v2 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypothesesV2 q p c)
    (G : Type u) [Group G] [Fintype G]
    (hext : IsCyclicPrimePowerExtremalAt q p G) :
    psiRatio G = c := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  haveI : NeZero p := ⟨HE.p_prime.ne_zero⟩
  haveI : NeZero q := ⟨HE.base.q_prime.ne_zero⟩
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hpsi : psi G = psi (E.group × cyclicZMod m) := psi_mulEquiv e
  have hcardG : Fintype.card G = Fintype.card (E.group × cyclicZMod m) :=
    Fintype.card_congr e.toEquiv
  have hcop_pq_m : (p * q).Coprime m := hmcop.symm
  have hcop_p_m : p.Coprime m :=
    hcop_pq_m.of_dvd_left (dvd_mul_right p q)
  have hcop_q_m : q.Coprime m :=
    hcop_pq_m.of_dvd_left (dvd_mul_left q p)
  have hcop_q2_m : (q ^ 2).Coprime m := hcop_q_m.pow_left 2
  have hcop_card_m : (p * q ^ 2).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_p_m, hcop_q2_m⟩
  have hcoptype : (Fintype.card E.group).Coprime (Fintype.card (cyclicZMod m)) := by
    rw [E.card_group]
    have hmcard : Fintype.card (cyclicZMod m) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod m
    rw [hmcard]
    exact hcop_card_m
  have hprod : psiRatio (E.group × cyclicZMod m) =
      (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1 := by
    rw [psiRatio_prod_of_coprime _ _ hcoptype,
      E.psiRatio_group_formula HE.p_prime HE.base.q_prime HE.q_dvd_p_sub_one,
      psiRatio_of_cyclic, mul_one]
  have hratioG : psiRatio G = psiRatio (E.group × cyclicZMod m) := by
    dsimp [psiRatio]
    rw [hpsi, hcardG]
  exact hratioG.trans (hprod.trans HE.c_eq_config.symm)



/-- Forward parametric equality classification: in the stated numerical
situation, every group in the `q²` scope attaining `c` has the cyclic
prime-power extremal shape at `p`. -/
theorem equality_imp_isCyclicPrimePowerExtremalAt_v2 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypothesesV2 q p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsCyclicPrimePowerExtremalAt q p G := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
      Fintype.card H = n →
      ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = q → q ^ 2 ∣ Fintype.card H →
      ¬ Group.IsNilpotent H → psiRatio H = c → IsCyclicPrimePowerExtremalAt q p H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard hoddH hqminH hq2H hnnH heqH
      have hge : c ≤ psiRatio H := le_of_eq heqH.symm
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H →
          ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
          ¬ Group.IsNilpotent K → psiRatio K = c →
          IsCyclicPrimePowerExtremalAt q p K := by
        intro K hgrK hfinK hlt hoddK hqminK hq2K hnnK heqK
        have hltn : Fintype.card K < n := by
          rw [← hcard]
          exact hlt
        exact ih (Fintype.card K) hltn rfl hoddK hqminK hq2K hnnK heqK
      let r : ℕ := (Fintype.card H).maxPrimeFac
      have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac
        (G := H) HE.base.q_prime hoddH hqminH hq2H hnnH hrdef
      have hrne2 : r ≠ 2 :=
        ne_of_gt (lt_of_le_of_lt HE.base.q_prime.two_le hqr)
      have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
      obtain ⟨tr, htr⟩ := hrodd
      have hqodd : Odd q := HE.base.q_prime.odd_of_ne_two HE.base.q_odd
      obtain ⟨tq, htq⟩ := hqodd
      have hqge3 : 3 ≤ q := by
        have hq2le : 2 ≤ q := HE.base.q_prime.two_le
        omega
      have hrge5 : 5 ≤ r := by omega
      have hrdvd : r ∣ Nat.card H := by
        have h0 : r ∣ Fintype.card H := by
          rw [← hrdef]
          exact Nat.maxPrimeFac_dvd
        simpa [Nat.card_eq_fintype_card] using h0
      have hoddNat : ¬ 2 ∣ Nat.card H := by
        intro h2
        exact hoddH (by simpa [Nat.card_eq_fintype_card] using h2)
      obtain ⟨x, hxlt⟩ :=
        exists_zpowers_index_lt_two_of_large_ratio_of_ge_param (G := H)
          HE.base.q_prime HE.base.c_pos hqminH hrdef
          (HE.base.step1 r hrprime hqr) hge
      by_cases hdiv : r ∣ (Subgroup.zpowers x).index
      · have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
        have hidxeq : (Subgroup.zpowers x).index = r :=
          zpowers_index_eq_of_dvd_of_lt_two_mul hrprime hidxpos hdiv hxlt
        obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
          thm31Statement_proved hrdef x hidxeq
        rcases htri with hPcyclic | hnil | hcase3
        · letI := hPnormal
          letI := hPcyclic
          exact step4_eq_param_v2 HE (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
            P heqH hrec
        · exact absurd hnil hnnH
        · exact (false_of_primeIndexCase3_of_ge_with_dvd (G := H) HE.base.case3 hqminH
            hrprime hqr hrge5 P F hcase3 hge).elim
      · obtain ⟨P, hPnormal, hPcyclic⟩ :=
          exists_normal_cyclic_sylow_of_small_index (G := H) hrprime hrdvd hoddNat
            x hxlt hdiv
        letI := hPnormal
        letI := hPcyclic
        exact step4_eq_param_v2 HE (G := H) hrprime hqr hoddH hqminH hq2H hnnH hrdvd
          P heqH hrec
  exact key (Fintype.card G) rfl hodd hqmin hq2 hnn heqG



/-- The parametric equality characterisation at a fixed extremal prime. -/
theorem cyclicPrimePower_equality_iff_at_v2 {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypothesesV2 q p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = c ↔ IsCyclicPrimePowerExtremalAt q p G :=
  ⟨fun heq => equality_imp_isCyclicPrimePowerExtremalAt_v2 HE G hodd hqmin hq2 hnn heq,
    psiRatio_eq_of_isCyclicPrimePowerExtremalAt_v2 HE G⟩



/-- **Parametric Step 4b equality chain.**  In the noncentralising
configuration, equality to the configuration constant forces the extremal
structure. -/
theorem step4b_eq_param {q p : ℕ} {c : ℚ} (HE : Q2EqualityHypotheses q p c)
    {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (hq2F : q ^ 2 ∣ Nat.card F)
    (hminF : (Nat.card F).minFac = q)
    (hproper : centralizerIn P F ≠ ⊤)
    (heq : psiRatio G = c) :
    IsCyclicPrimePowerExtremalAt q p G :=
  step4b_eq_param_v2 HE.toV2 hrprime hqr ha hcard hcomp hcop hoddF hq2F
    hminF hproper heq



/-- The shared parametric Step 4 branch in the equality case: a cyclic normal
Sylow `r`-subgroup, its complement, and the centralising/noncentralising
dichotomy, producing the extremal structure. -/
theorem step4_eq_param {q p : ℕ} {c : ℚ} (HE : Q2EqualityHypotheses q p c)
    {G : Type u} [Group G] [Fintype G]
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (heq : psiRatio G = c)
    (hrec : ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K < Fintype.card G →
      ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ 2 ∣ Fintype.card K →
      ¬ Group.IsNilpotent K → psiRatio K = c → IsCyclicPrimePowerExtremalAt q p K) :
    IsCyclicPrimePowerExtremalAt q p G :=
  step4_eq_param_v2 HE.toV2 hrprime hqr hodd hqmin hq2 hnonnil hrdvd P heq hrec



/-- The backward direction: groups of the parametric extremal shape attain the
configuration constant. -/
theorem psiRatio_eq_of_isCyclicPrimePowerExtremalAt {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypotheses q p c)
    (G : Type u) [Group G] [Fintype G]
    (hext : IsCyclicPrimePowerExtremalAt q p G) :
    psiRatio G = c :=
  psiRatio_eq_of_isCyclicPrimePowerExtremalAt_v2 HE.toV2 G hext

/-- Forward parametric equality classification: in the stated numerical
situation, every group in the `q²` scope attaining `c` has the cyclic
prime-power extremal shape at `p`. -/
theorem equality_imp_isCyclicPrimePowerExtremalAt {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypotheses q p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsCyclicPrimePowerExtremalAt q p G :=
  equality_imp_isCyclicPrimePowerExtremalAt_v2 HE.toV2 G hodd hqmin hq2 hnn heqG

/-- The parametric equality characterisation at a fixed extremal prime. -/
theorem cyclicPrimePower_equality_iff_at {q p : ℕ} {c : ℚ}
    (HE : Q2EqualityHypotheses q p c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = c ↔ IsCyclicPrimePowerExtremalAt q p G :=
  ⟨fun heq => equality_imp_isCyclicPrimePowerExtremalAt_v2 HE.toV2 G hodd hqmin hq2 hnn heq,
    psiRatio_eq_of_isCyclicPrimePowerExtremalAt_v2 HE.toV2 G⟩

/-- Repackage the fixed-prime extremal shape in the prime-quantified form. -/
theorem isCyclicPrimePowerExtremal_of_at {q p : ℕ}
    (hp : p.Prime) (hdiv : q ∣ p - 1)
    {G : Type u} [Group G] [Fintype G]
    (hext : IsCyclicPrimePowerExtremalAt q p G) :
    IsCyclicPrimePowerExtremal q G := by
  obtain ⟨m, hmpos, hmcop, E, hEiso⟩ := hext
  exact ⟨p, m, E, hp, hdiv, hmpos, hmcop, hEiso⟩


end PsiQ2
