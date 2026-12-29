import PsiQ2.General.CyclicDropPow
import PsiQ2.Parametric.PrimePrimeExtremal

/-!
# The extremal groups `C_p ⋊ C_{qᵏ}` (GT Brief 15)

For primes `q, p` with `q ∣ p - 1` and `k ≥ 1`, this module constructs the
semidirect product `C_p ⋊ C_{qᵏ}` in which a generator of `C_{qᵏ}` acts by an
automorphism of order exactly `q`.  It reuses the configuration structure
`CyclicPrimePowerConfig p q`, which stores only the automorphism, and proves
the order, the kernel, non-nilpotence, the exact `psiRatio` formula and
uniqueness up to isomorphism.  Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

namespace CyclicPrimePowerConfig

variable {p q k : ℕ} (E : CyclicPrimePowerConfig p q) (hk : 1 ≤ k)

include hk in
lemma alpha_pow_prime_pow : E.alpha ^ q ^ k = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [E.alpha_order]
  exact dvd_pow_self q (by omega)

/-- The action of `C_{qᵏ}` on `C_p` sending the standard generator to the
automorphism of order `q` stored in the configuration. -/
noncomputable def powAction : cyclicZMod (q ^ k) →* MulAut (cyclicZMod p) :=
  cyclicAutAction E.alpha (E.alpha_pow_prime_pow hk)

/-- The semidirect product `C_p ⋊ C_{qᵏ}` with action of order exactly `q`. -/
abbrev powGroup : Type := cyclicZMod p ⋊[E.powAction hk] cyclicZMod (q ^ k)

noncomputable instance fintypePowGroup [NeZero p] [NeZero q] : Fintype (E.powGroup hk) :=
  Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := E.powAction hk)).symm

lemma powAction_gen (hq : q.Prime) :
    E.powAction hk (cyclicZModGen (q ^ k)) = E.alpha :=
  cyclicAutAction_gen E.alpha (E.alpha_pow_prime_pow hk) (pow_ne_zero k hq.ne_zero)

/-- The kernel of the action has order `qᵏ⁻¹`. -/
theorem card_powAction_ker (hq : q.Prime) :
    Nat.card (E.powAction hk).ker = q ^ (k - 1) := by
  rw [powAction, card_cyclicAutAction_ker (pow_ne_zero k hq.ne_zero) hq E.alpha
    (E.alpha_pow_prime_pow hk) E.alpha_order]
  apply Nat.div_eq_of_eq_mul_left hq.pos
  rw [← pow_succ]
  congr 1
  omega

/-- The normal cyclic `C_p` subgroup of `C_p ⋊ C_{qᵏ}`. -/
noncomputable def powP : Subgroup (E.powGroup hk) :=
  (SemidirectProduct.rightHom (φ := E.powAction hk)).ker

/-- The cyclic complement `C_{qᵏ}` of `C_p ⋊ C_{qᵏ}`. -/
noncomputable def powF : Subgroup (E.powGroup hk) :=
  (SemidirectProduct.inr (φ := E.powAction hk)).range

instance powP_normal : (E.powP hk).Normal := by
  dsimp [powP]
  infer_instance

lemma powP_eq_inl_range :
    E.powP hk = (SemidirectProduct.inl (φ := E.powAction hk)).range := by
  dsimp [powP]
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]

noncomputable def cpEquivPowP : cyclicZMod p ≃* E.powP hk :=
  (MonoidHom.ofInjective (f := (SemidirectProduct.inl (φ := E.powAction hk)))
    SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr (E.powP_eq_inl_range hk).symm)

noncomputable def cqEquivPowF : cyclicZMod (q ^ k) ≃* E.powF hk :=
  MonoidHom.ofInjective (f := (SemidirectProduct.inr (φ := E.powAction hk)))
    SemidirectProduct.inr_injective

lemma card_powP [NeZero p] : Nat.card (E.powP hk) = p :=
  (Nat.card_congr (E.cpEquivPowP hk).symm.toEquiv).trans (natCard_cyclicZMod p)

lemma card_powF [NeZero q] : Nat.card (E.powF hk) = q ^ k :=
  (Nat.card_congr (E.cqEquivPowF hk).symm.toEquiv).trans (natCard_cyclicZMod (q ^ k))

instance isCyclic_powP : IsCyclic (E.powP hk) :=
  (E.cpEquivPowP hk).isCyclic.mp inferInstance

instance isCyclic_powF : IsCyclic (E.powF hk) :=
  (E.cqEquivPowF hk).isCyclic.mp inferInstance

/-- The group `C_p ⋊ C_{qᵏ}` has order `p * qᵏ`. -/
lemma card_powGroup [NeZero p] [NeZero q] : Fintype.card (E.powGroup hk) = p * q ^ k := by
  have h := Nat.card_congr (SemidirectProduct.equivProd (φ := E.powAction hk))
  rw [Nat.card_prod, natCard_cyclicZMod, natCard_cyclicZMod] at h
  rw [← Nat.card_eq_fintype_card]
  exact h

lemma coprime_card_powP_powF [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (Nat.card (E.powP hk)).Coprime (Nat.card (E.powF hk)) := by
  rw [E.card_powP hk, E.card_powF hk]
  exact Nat.Coprime.pow_right k ((Nat.coprime_primes hp hq).mpr hne)

lemma isComplement'_powP_powF [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Subgroup.IsComplement' (E.powP hk) (E.powF hk) := by
  apply Subgroup.isComplement'_of_coprime
  · rw [E.card_powP hk, E.card_powF hk, Nat.card_eq_fintype_card, E.card_powGroup hk]
  · exact E.coprime_card_powP_powF hk hp hq hne

lemma pow_inr_mul_inl (g : cyclicZMod (q ^ k)) (n : cyclicZMod p) :
    (SemidirectProduct.inr g : E.powGroup hk) * SemidirectProduct.inl n =
      SemidirectProduct.inl (E.powAction hk g n) * SemidirectProduct.inr g := by
  ext <;> simp

lemma pow_inl_mul_inr_mk (n : cyclicZMod p) (g : cyclicZMod (q ^ k)) :
    (SemidirectProduct.inl n : E.powGroup hk) * SemidirectProduct.inr g = ⟨n, g⟩ :=
  (SemidirectProduct.mk_eq_inl_mul_inr g n).symm

/-- The centralising elements of the complement are exactly the kernel of the
action. -/
theorem mem_centralizerIn_powP_powF [NeZero p] [NeZero q] (g : cyclicZMod (q ^ k)) :
    E.cqEquivPowF hk g ∈ centralizerIn (E.powP hk) (E.powF hk) ↔ E.powAction hk g = 1 := by
  have hF : ((E.cqEquivPowF hk g : E.powF hk) : E.powGroup hk) = SemidirectProduct.inr g := rfl
  have hP : ∀ n : cyclicZMod p,
      ((E.cpEquivPowP hk n : E.powP hk) : E.powGroup hk) = SemidirectProduct.inl n := fun _ => rfl
  rw [mem_centralizerIn]
  constructor
  · intro h
    apply DFunLike.ext_iff.mpr
    intro n
    have hx := h (E.cpEquivPowP hk n)
    rw [hP, hF, E.pow_inr_mul_inl hk, E.pow_inl_mul_inr_mk hk, E.pow_inl_mul_inr_mk hk] at hx
    exact (congrArg SemidirectProduct.left hx).symm
  · intro h1 x
    rw [hF]
    obtain ⟨n, rfl⟩ := (E.cpEquivPowP hk).surjective x
    rw [hP, E.pow_inr_mul_inl hk, h1]
    change SemidirectProduct.inl n * SemidirectProduct.inr g =
      SemidirectProduct.inl ((1 : MulAut (cyclicZMod p)) n) * SemidirectProduct.inr g
    rw [MulAut.one_apply]

theorem centralizerIn_powP_powF_eq_map_ker [NeZero p] [NeZero q] :
    centralizerIn (E.powP hk) (E.powF hk) =
      (E.powAction hk).ker.map (E.cqEquivPowF hk).toMonoidHom := by
  ext x
  obtain ⟨g, rfl⟩ := (E.cqEquivPowF hk).surjective x
  constructor
  · intro h
    rw [Subgroup.mem_map]
    exact ⟨g, (E.mem_centralizerIn_powP_powF hk g).mp h, rfl⟩
  · intro hmem
    rw [Subgroup.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    apply (E.mem_centralizerIn_powP_powF hk g).mpr
    have hyg : y = g := (E.cqEquivPowF hk).injective hyx
    rw [← hyg]
    exact hy

/-- The centraliser of `C_p` in the complement has order `qᵏ⁻¹`. -/
theorem card_centralizerIn_powP_powF [NeZero p] [NeZero q] (hq : q.Prime) :
    Nat.card (centralizerIn (E.powP hk) (E.powF hk)) = q ^ (k - 1) := by
  rw [E.centralizerIn_powP_powF_eq_map_ker hk,
    Subgroup.card_map_of_injective (f := (E.cqEquivPowF hk).toMonoidHom)
      (K := (E.powAction hk).ker) (E.cqEquivPowF hk).injective]
  exact E.card_powAction_ker hk hq

/-- The group `C_p ⋊ C_{qᵏ}` is not nilpotent. -/
theorem not_nilpotent_powGroup [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    ¬ Group.IsNilpotent (E.powGroup hk) := by
  intro hn
  have : Group.IsNilpotent (E.powGroup hk) := hn
  have hne : p ≠ q := prime_ne_of_prime_dvd_pred hp hq hdiv
  have hx : orderOf (SemidirectProduct.inl (cyclicZModGen p) : E.powGroup hk) = p := by
    rw [orderOf_injective _ SemidirectProduct.inl_injective]
    exact orderOf_cyclicZModGen p
  have hy : orderOf (SemidirectProduct.inr (cyclicZModGen (q ^ k)) : E.powGroup hk) = q ^ k := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_cyclicZModGen (q ^ k)
  have hcoporders : (orderOf (SemidirectProduct.inl (cyclicZModGen p) : E.powGroup hk)).Coprime
      (orderOf (SemidirectProduct.inr (cyclicZModGen (q ^ k)) : E.powGroup hk)) := by
    rw [hx, hy]
    exact Nat.Coprime.pow_right k ((Nat.coprime_primes hp hq).mpr hne)
  have key : (SemidirectProduct.inl (cyclicZModGen p) : E.powGroup hk) *
      SemidirectProduct.inr (cyclicZModGen (q ^ k)) =
      (SemidirectProduct.inr (cyclicZModGen (q ^ k)) : E.powGroup hk) *
        SemidirectProduct.inl (cyclicZModGen p) :=
    Group.IsNilpotent.commute_of_orderOf_coprime hcoporders
  rw [E.pow_inr_mul_inl hk, E.pow_inl_mul_inr_mk hk, E.pow_inl_mul_inr_mk hk] at key
  have hleft := congrArg SemidirectProduct.left key
  change cyclicZModGen p = E.powAction hk (cyclicZModGen (q ^ k)) (cyclicZModGen p) at hleft
  rw [E.powAction_gen hk hq] at hleft
  have haone : E.alpha = 1 := mulAut_eq_one_of_apply_gen_eq_gen E.alpha hleft.symm
  have horderone : orderOf E.alpha = 1 := by
    rw [haone]
    exact orderOf_one
  rw [E.alpha_order] at horderone
  exact hq.ne_one horderone

/-- The exact normalised sum of element orders of `C_p ⋊ C_{qᵏ}`. -/
theorem psiRatio_powGroup_formula [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) :
    psiRatio (E.powGroup hk) = (1 - u p 1) * dropRatio q k + u p 1 := by
  classical
  have hne : p ≠ q := prime_ne_of_prime_dvd_pred hp hq hdiv
  have hcardP : Nat.card (E.powP hk) = p ^ 1 := by
    rw [pow_one]
    exact E.card_powP hk
  have hbase := psiRatio_eq_centralizer_ratio_form (G := E.powGroup hk)
    (P := E.powP hk) (F := E.powF hk) hp (show 0 < 1 from Nat.one_pos) hcardP
    (E.isComplement'_powP_powF hk hp hq hne) (E.coprime_card_powP_powF hk hp hq hne)
  have hcardPft : Fintype.card (E.powP hk) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_powP hk
  have hcardFft : Fintype.card (E.powF hk) = q ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_powF hk
  have hcardZft :
      Fintype.card (centralizerIn (E.powP hk) (E.powF hk)) = q ^ (k - 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact E.card_centralizerIn_powP_powF hk hq
  have hpsiZ : psi (centralizerIn (E.powP hk) (E.powF hk)) = psiC (q ^ (k - 1)) := by
    rw [psi_of_cyclic (centralizerIn (E.powP hk) (E.powF hk)), hcardZft]
  have hpsiF : psi (E.powF hk) = psiC (q ^ k) := by
    rw [psi_of_cyclic (E.powF hk), hcardFft]
  rw [hcardPft, hcardFft, hpsiZ, hpsiF] at hbase
  have hden : (psiC (q ^ k) : ℚ) ≠ 0 := by
    exact_mod_cast (psiC_pos (pow_ne_zero k hq.ne_zero)).ne'
  rw [div_self hden, mul_one] at hbase
  rw [u, pow_one, dropRatio]
  exact hbase

end CyclicPrimePowerConfig

/-- Two actions of `C_{qᵏ}` on `C_p` with kernel of order `qᵏ⁻¹` give
isomorphic semidirect products. -/
theorem semidirect_pow_unique {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (φ ψ : cyclicZMod (q ^ k) →* MulAut (cyclicZMod p))
    (hφ : orderOf (φ (cyclicZModGen (q ^ k))) = q)
    (hψ : orderOf (ψ (cyclicZModGen (q ^ k))) = q) :
    Nonempty ((cyclicZMod p ⋊[φ] cyclicZMod (q ^ k)) ≃*
      (cyclicZMod p ⋊[ψ] cyclicZMod (q ^ k))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclic (MulAut (cyclicZMod p)) := isCyclic_mulAut_cyclicZMod_prime hp
  obtain ⟨i, hi_lt, hi_ne, hpow⟩ := exists_pow_eq_of_orderOf_eq_prime hq hψ hφ
  have hnotdvd : ¬ q ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi_ne) hi_lt
  have hcop : (Nat.card (cyclicZMod (q ^ k))).Coprime i := by
    rw [natCard_cyclicZMod]
    exact (hq.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
  let σ : MulAut (cyclicZMod (q ^ k)) := powerAutOfCoprime _ i hcop
  have hcomp : φ = ψ.comp σ := by
    apply hom_cyclicZMod_ext (pow_ne_zero k hq.ne_zero)
    calc φ (cyclicZModGen (q ^ k)) = ψ (cyclicZModGen (q ^ k)) ^ i := hpow.symm
      _ = ψ (cyclicZModGen (q ^ k) ^ i) := (map_pow ψ _ i).symm
      _ = (ψ.comp σ) (cyclicZModGen (q ^ k)) := rfl
  have hcompat : ∀ g : cyclicZMod (q ^ k),
      (φ g).trans (MulEquiv.refl (cyclicZMod p)) =
        (MulEquiv.refl (cyclicZMod p)).trans (ψ (σ g)) := by
    intro g
    have hpoint : φ g = ψ (σ g) := by
      rw [hcomp]
      rfl
    rw [hpoint]
    rfl
  exact ⟨SemidirectProduct.congr (MulEquiv.refl (cyclicZMod p)) σ hcompat⟩

/-- **Uniqueness of `C_p ⋊ C_{qᵏ}`.**  A semidirect product of a cyclic group
of order `p` by a cyclic group of order `qᵏ`, acting with kernel of order
`qᵏ⁻¹`, is isomorphic to a standard configuration. -/
theorem semidirect_pow_unique_of_cyclic {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1) (hk : 1 ≤ k)
    {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    (φ : H →* MulAut N) [IsCyclic N] (hcardN : Nat.card N = p)
    [IsCyclic H] (hcardH : Nat.card H = q ^ k) (hker : Nat.card φ.ker = q ^ (k - 1)) :
    ∃ E : CyclicPrimePowerConfig p q, Nonempty ((N ⋊[φ] H) ≃* E.powGroup hk) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let E : CyclicPrimePowerConfig p q := cyclicPrimePowerConfigOfPrimes hp hq hdiv
  let iN : N ≃* cyclicZMod p :=
    mulEquivOfCyclicCardEq (hcardN.trans (natCard_cyclicZMod p).symm)
  let iH : H ≃* cyclicZMod (q ^ k) :=
    mulEquivOfCyclicCardEq (hcardH.trans (natCard_cyclicZMod (q ^ k)).symm)
  let φ' : cyclicZMod (q ^ k) →* MulAut (cyclicZMod p) :=
    (MulAut.congr iN).toMonoidHom.comp (φ.comp iH.symm.toMonoidHom)
  let xH : H := iH.symm (cyclicZModGen (q ^ k))
  have hgenH : orderOf xH = q ^ k := by
    rw [MulEquiv.orderOf_eq]
    exact orderOf_cyclicZModGen (q ^ k)
  have hztop : Subgroup.zpowers xH = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hgenH, hcardH]
  have hrangeph : φ.range = Subgroup.zpowers (φ xH) := by
    rw [MonoidHom.range_eq_map, ← hztop, MonoidHom.map_zpowers]
  have hordq : orderOf (φ xH) = q := by
    have hcard := Subgroup.card_ker_mul_card_range φ
    rw [hker, hcardH, hrangeph, Nat.card_zpowers] at hcard
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (k - 1)) (hcard.trans ?_)
    rw [← pow_succ]
    congr 1
    omega
  have hord' : orderOf (φ' (cyclicZModGen (q ^ k))) = q := by
    have hcmp : φ' (cyclicZModGen (q ^ k)) = (MulAut.congr iN) (φ xH) := by
      simp [φ', xH]
    rw [hcmp]
    exact (MulEquiv.orderOf_eq (MulAut.congr iN) _).trans hordq
  have hordE : orderOf (E.powAction hk (cyclicZModGen (q ^ k))) = q := by
    rw [E.powAction_gen hk hq]
    exact E.alpha_order
  obtain ⟨e⟩ := semidirect_pow_unique hp hq φ' (E.powAction hk) hord' hordE
  exact ⟨E, ⟨(SemidirectProduct.congr' iN iH).trans e⟩⟩

universe u

/-- The first extremal shape for exponent `k`: `(C_p ⋊ C_{qᵏ}) × C_m` with
`m > 0` coprime to `p q` and action of order exactly `q`.  The condition
`1 ≤ k`, without which there is no such action, is part of the definition. -/
def IsPowExtremalAt (q k p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ hk : 1 ≤ k, ∃ m : ℕ, 0 < m ∧ m.Coprime (p * q) ∧
    ∃ E : CyclicPrimePowerConfig p q, Nonempty (G ≃* (E.powGroup hk × cyclicZMod m))

/-- Groups of the first extremal shape attain the configuration value. -/
theorem psiRatio_eq_of_isPowExtremalAt {q k p : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1)
    (G : Type u) [Group G] [Fintype G] (hext : IsPowExtremalAt q k p G) :
    psiRatio G = (1 - u p 1) * dropRatio q k + u p 1 := by
  classical
  obtain ⟨hk, m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero m := ⟨hmpos.ne'⟩
  have hcop_card_m : (p * q ^ k).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨hmcop.symm.of_dvd_left (dvd_mul_right p q),
      (hmcop.symm.of_dvd_left (dvd_mul_left q p)).pow_left k⟩
  have hcoptype : (Fintype.card (E.powGroup hk)).Coprime (Fintype.card (cyclicZMod m)) := by
    have hmcard : Fintype.card (cyclicZMod m) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod m
    rw [E.card_powGroup hk, hmcard]
    exact hcop_card_m
  have hratioG : psiRatio G = psiRatio (E.powGroup hk × cyclicZMod m) := by
    rw [psiRatio, psiRatio, psi_mulEquiv e, Fintype.card_congr e.toEquiv]
  rw [hratioG, psiRatio_prod_of_coprime _ _ hcoptype, E.psiRatio_powGroup_formula hk hp hq hdiv,
    psiRatio_of_cyclic, mul_one]

end PsiQ2
