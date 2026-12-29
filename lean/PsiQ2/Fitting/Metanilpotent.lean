import PsiQ2.General.CyclicArithmetic
import Mathlib.NumberTheory.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Metanilpotent groups and cyclic normal subgroups (GT Brief 19)

A finite group is metanilpotent (Fitting length at most two) if it has a nilpotent
normal subgroup with nilpotent quotient. This file proves two facts about a cyclic
normal subgroup `K` of a finite group `G`:

* `G` is metanilpotent as soon as `G ⧸ K` is;
* if `K` is a `p`-group, the order sum over a coset of `K` is at most the order of the
  coset times a weight `Fitting.eps` that depends only on `p`, `|K|` and that order.

Unconditional.
-/

namespace PsiQ2

open Finset

/-- Fitting length at most two: a nilpotent normal subgroup with nilpotent quotient. -/
def Metanilpotent (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, ∃ _ : N.Normal, Group.IsNilpotent N ∧ Group.IsNilpotent (G ⧸ N)

namespace Fitting

lemma le_psiC (n : ℕ) : n ≤ psiC n := by
  rw [psiC_apply]
  have h : ∑ d ∈ n.divisors, Nat.totient d ≤ ∑ d ∈ n.divisors, d * Nat.totient d :=
    Finset.sum_le_sum fun d hd => Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors hd)
  rwa [Nat.sum_totient] at h

/-! ## Lemma 1: a cyclic normal subgroup does not change metanilpotency -/

/-- Lemma 1: a cyclic normal subgroup does not change metanilpotency. -/
theorem metanilpotent_of_quotient_cyclic {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] [IsCyclic K] (h : Metanilpotent (G ⧸ K)) : Metanilpotent G := by
  obtain ⟨N, hNn, hN, hQ⟩ := h
  set F : Subgroup G := N.comap (QuotientGroup.mk' K) with hF
  have hFn : F.Normal := hNn.comap _
  set C : Subgroup G := Subgroup.centralizer (K : Set G) with hC
  set D : Subgroup G := C ⊓ F with hD
  have hDn : D.Normal := inferInstance
  -- `D` is a central extension of a subgroup of the nilpotent group `N`
  have hDnil : Group.IsNilpotent D := by
    let f : D →* N :=
      ((QuotientGroup.mk' K).comp D.subtype).codRestrict N fun d => d.2.2
    refine Subgroup.isNilpotent_of_ker_le_center f (fun d hd => ?_)
    have hdK : (d : G) ∈ K := by
      have h1 : (QuotientGroup.mk' K) (d : G) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hd)
      exact (QuotientGroup.eq_one_iff _).1 h1
    refine Subgroup.mem_center_iff.2 fun e => ?_
    have he : (e : G) ∈ C := e.2.1
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.1 he (d : G) hdK).symm)
  refine ⟨D, hDn, hDnil, ?_⟩
  -- `G ⧸ D` embeds in (action on `K`) × (`G ⧸ F`)
  let α : G →* MulAut K := MulAut.conjNormal
  let β : G →* (G ⧸ K) ⧸ N := (QuotientGroup.mk' N).comp (QuotientGroup.mk' K)
  have hker : (α.prod β).ker = D := by
    ext g
    have hα : α g = 1 ↔ g ∈ C := by
      constructor
      · intro h1
        refine Subgroup.mem_centralizer_iff.2 fun k hk => ?_
        have h2 := congrArg (fun σ : MulAut K => ((σ ⟨k, hk⟩ : K) : G)) h1
        simp only [α, MulAut.conjNormal_apply, MulAut.one_apply] at h2
        exact (mul_inv_eq_iff_eq_mul.1 h2).symm
      · intro h1
        refine MulEquiv.ext fun k => Subtype.ext ?_
        simp only [α, MulAut.conjNormal_apply, MulAut.one_apply]
        exact mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_centralizer_iff.1 h1 (k : G) k.2).symm
    have hβ : β g = 1 ↔ g ∈ F := by
      simp [β, hF, QuotientGroup.eq_one_iff]
    simp only [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one, hα, hβ, hD,
      Subgroup.mem_inf]
  have hab : Group.IsNilpotent (MulAut K) := by
    have e := IsCyclic.mulAutMulEquiv K
    let _ : CommGroup (MulAut K) :=
      { (inferInstance : Group (MulAut K)) with
        mul_comm := fun a b => e.injective (by rw [map_mul, map_mul, mul_comm]) }
    exact CommGroup.isNilpotent
  have hprod : Group.IsNilpotent (MulAut K × (G ⧸ K) ⧸ N) := inferInstance
  have hinj : Function.Injective (QuotientGroup.kerLift (α.prod β)) :=
    QuotientGroup.kerLift_injective _
  have : Group.IsNilpotent (G ⧸ (α.prod β).ker) :=
    Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.kerLift (α.prod β))
      (by rw [(MonoidHom.ker_eq_bot_iff _).2 hinj]; exact bot_le)
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hker)

/-! ## Lemma 2: order sums over a cyclic normal `p`-subgroup -/

/-- the weight a prime `p`, occurring to the power `a` in the cyclic subgroup, gives to an element of
order `t` in the quotient -/
def eps (p a t : ℕ) : ℕ := if p ∣ t then p ^ (2 * a) else psiC (p ^ a)

/-- An automorphism of a cyclic `p`-group that fixes a non-trivial element has `p`-power order. -/
lemma aut_eq_one_of_fixed {K : Type*} [Group K] [Finite K] [IsCyclic K] {p a t : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ a) (σ : MulAut K) (ht : σ ^ t = 1) (hpt : ¬ p ∣ t)
    {k : K} (hk : k ≠ 1) (hfix : σ k = k) : σ = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.1 (hg (σ g))
  have hσ : ∀ x : K, σ x = x ^ r := by
    intro x
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    rw [← hi, map_zpow, ← hr, ← zpow_mul, ← zpow_mul, mul_comm]
  have hord : orderOf g = p ^ a := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hK]
  -- `p ∣ r - 1`, because `k ≠ 1` is fixed
  have hr1 : (p : ℤ) ∣ r - 1 := by
    have h1 : k ^ (r - 1) = 1 := by
      rw [zpow_sub, zpow_one, ← hσ, hfix, mul_inv_cancel]
    have h2 : (orderOf k : ℤ) ∣ r - 1 := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h3 : orderOf k ∣ p ^ a := hK ▸ orderOf_dvd_natCard k
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h3
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hk (orderOf_eq_one_iff.1 (by simpa using hj))
    exact dvd_trans (by rw [hj]; exact_mod_cast dvd_pow_self p hj0) h2
  have hpow : σ ^ (p ^ a) = 1 := by
    have hiter : ∀ (m : ℕ) (x : K), (σ ^ m) x = x ^ (r ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro x
        rw [pow_succ, MulAut.mul_apply, hσ, ih, ← zpow_mul, pow_succ, mul_comm]
    have hdvd : ((p ^ a : ℕ) : ℤ) ∣ r ^ (p ^ a) - 1 := by
      have h := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := r) (b := 1) hr1 a
      rw [one_pow] at h
      push_cast
      exact dvd_trans (pow_dvd_pow _ (Nat.le_succ a)) h
    refine MulEquiv.ext fun x => ?_
    rw [hiter, MulAut.one_apply]
    have hx : (orderOf x : ℤ) ∣ r ^ (p ^ a) - 1 :=
      dvd_trans (by exact_mod_cast (hK ▸ orderOf_dvd_natCard x)) hdvd
    have := orderOf_dvd_iff_zpow_eq_one.1 hx
    rwa [zpow_sub, zpow_one, mul_inv_eq_one] at this
  have h1 : orderOf σ ∣ p ^ a := orderOf_dvd_of_pow_eq_one hpow
  have h2 : orderOf σ ∣ t := orderOf_dvd_of_pow_eq_one ht
  have hco : (p ^ a).Coprime t := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hco h1 h2)

lemma orderOf_eq_mul_quotient {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal] (g : G) :
    orderOf g = orderOf (g : G ⧸ K) * orderOf (g ^ orderOf (g : G ⧸ K)) := by
  have hdvd : orderOf (g : G ⧸ K) ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' K) g
  have h0 : orderOf (g : G ⧸ K) ≠ 0 := (orderOf_pos _).ne'
  rw [orderOf_pow_of_dvd h0 hdvd, Nat.mul_div_cancel' hdvd]

lemma pow_orderOf_mem {G : Type*} [Group G] (K : Subgroup G) [K.Normal] (g : G) :
    g ^ orderOf (g : G ⧸ K) ∈ K := by
  have h := pow_orderOf_eq_one (g : G ⧸ K)
  rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h

/-- the bound over one coset -/
lemma fiber_bound {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [K.Normal] [IsCyclic K]
    [DecidableEq (G ⧸ K)] {p a : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ a) (x : G ⧸ K) :
    ∑ g ∈ univ.filter (fun g : G => (g : G ⧸ K) = x), orderOf g
      ≤ orderOf x * eps p a (orderOf x) := by
  classical
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective x
  set t := orderOf x with ht
  -- the coset is `g₀ K`
  have hsum : ∑ g ∈ univ.filter (fun g : G => (g : G ⧸ K) = x), orderOf g
      = ∑ k : K, orderOf (g₀ * k) := by
    refine (Finset.sum_bij (fun (k : K) _ => g₀ * (k : G)) (fun k _ => ?_) (fun k₁ _ k₂ _ h => ?_)
      (fun g hg => ?_) (fun _ _ => rfl)).symm
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [QuotientGroup.mk_mul_of_mem _ k.2, hg₀]
    · exact Subtype.ext (mul_left_cancel h)
    · have h : (g₀ : G ⧸ K) = g := by rw [hg₀, (mem_filter.1 hg).2]
      exact ⟨⟨g₀⁻¹ * g, QuotientGroup.eq.1 h⟩, mem_univ _, by simp⟩
  have hquot : ∀ k : K, ((g₀ * k : G) : G ⧸ K) = x := fun k => by
    rw [QuotientGroup.mk_mul_of_mem _ k.2, hg₀]
  have hord : ∀ k : K, orderOf (g₀ * k) = t * orderOf ((g₀ * k) ^ t) := fun k => by
    have := orderOf_eq_mul_quotient K (g₀ * (k : G))
    rwa [hquot k] at this
  have hmem : ∀ k : K, (g₀ * k) ^ t ∈ K := fun k => by
    have := pow_orderOf_mem K (g₀ * (k : G))
    rwa [hquot k] at this
  have hcard : Fintype.card K = p ^ a := by rw [← Nat.card_eq_fintype_card, hK]
  rw [hsum, Finset.sum_congr rfl (fun k _ => hord k), ← Finset.mul_sum]
  refine Nat.mul_le_mul_left t ?_
  unfold eps
  split_ifs with hpt
  · calc ∑ k : K, orderOf ((g₀ * k) ^ t) ≤ ∑ _k : K, p ^ a := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h : orderOf (⟨_, hmem k⟩ : K) ∣ p ^ a := hK ▸ orderOf_dvd_natCard _
          rw [Subgroup.orderOf_mk] at h
          exact Nat.le_of_dvd (pow_pos hp.pos a) h
      _ = p ^ (2 * a) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hcard, two_mul, pow_add]
  · -- conjugation by `g₀` on `K`
    set σ : MulAut K := MulAut.conjNormal g₀ with hσ
    have hσt : σ ^ t = 1 := by
      have h0 : g₀ ^ t ∈ K := by simpa using hmem 1
      rw [hσ, ← map_pow]
      refine MulEquiv.ext fun k => Subtype.ext ?_
      rw [MulAut.conjNormal_apply, MulAut.one_apply]
      have hc : (⟨_, h0⟩ : K) * k = k * ⟨_, h0⟩ := by
        let _ := IsCyclic.commGroup (α := K); exact mul_comm _ _
      have hc' : g₀ ^ t * (k : G) = k * g₀ ^ t := congrArg Subtype.val hc
      rw [hc', mul_inv_cancel_right]
    by_cases htriv : σ = 1
    · have hcomm : ∀ k : K, Commute g₀ (k : G) := fun k => by
        have h := congrArg (fun τ : MulAut K => ((τ k : K) : G)) htriv
        simp only [hσ, MulAut.conjNormal_apply, MulAut.one_apply] at h
        exact mul_inv_eq_iff_eq_mul.1 h
      have hinj : Function.Injective (fun k : K => (⟨_, hmem k⟩ : K)) := by
        intro k₁ k₂ h
        have h' : (g₀ * (k₁ : G)) ^ t = (g₀ * (k₂ : G)) ^ t := congrArg Subtype.val h
        rw [(hcomm k₁).mul_pow, (hcomm k₂).mul_pow] at h'
        have h'' : k₁ ^ t = k₂ ^ t := Subtype.ext (mul_left_cancel h')
        have hco : (Nat.card K).Coprime t := by
          rw [hK]; exact Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
        exact (powCoprime hco).injective h''
      have hbij := (Finite.injective_iff_bijective.1 hinj)
      have : ∑ k : K, orderOf ((g₀ * k) ^ t) = psi K := by
        unfold psi
        refine Fintype.sum_bijective _ hbij _ _ fun k => ?_
        rw [Subgroup.orderOf_mk]
      rw [this, psi_of_cyclic, hcard]
    · have h1 : ∀ k : K, (g₀ * k) ^ t = 1 := by
        intro k
        by_contra hne
        set y : K := ⟨_, hmem k⟩ with hy
        have hy1 : y ≠ 1 := fun h => hne (congrArg Subtype.val h)
        have hfix : σ y = y := by
          refine Subtype.ext ?_
          rw [hσ, MulAut.conjNormal_apply]
          have hc : (y : G) * (k : G) = (k : G) * y := by
            let _ := IsCyclic.commGroup (α := K)
            exact congrArg Subtype.val (mul_comm y k)
          have hself : (g₀ * k) * (y : G) = y * (g₀ * k) :=
            ((Commute.refl (g₀ * (k : G))).pow_right t).eq
          have : g₀ * (y : G) * k = y * g₀ * k := by
            rw [mul_assoc, hc, ← mul_assoc, hself, mul_assoc]
          rw [mul_right_cancel this, mul_inv_cancel_right]
        exact htriv (aut_eq_one_of_fixed hp hK σ hσt hpt hy1 hfix)
      rw [Finset.sum_congr rfl (fun k _ => by rw [h1 k, orderOf_one]), Finset.sum_const,
        smul_eq_mul, mul_one, Finset.card_univ, hcard]
      exact le_psiC _

/-- the weighted form of Lemma 2 for one prime -/
lemma sum_le_of_pSubgroup {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [K.Normal]
    [IsCyclic K] [Fintype (G ⧸ K)] {p a : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ a)
    (W : ℕ → ℕ) (hW : ∀ m j, W (m * p ^ j) = W m) :
    ∑ g : G, W (orderOf g) * orderOf g
      ≤ ∑ x : G ⧸ K, W (orderOf x) * (orderOf x * eps p a (orderOf x)) := by
  classical
  rw [← Finset.sum_fiberwise (g := fun g : G => (g : G ⧸ K)) univ]
  refine Finset.sum_le_sum fun x _ => ?_
  have hWx : ∀ g ∈ univ.filter (fun g : G => (g : G ⧸ K) = x),
      W (orderOf g) * orderOf g = W (orderOf x) * orderOf g := by
    intro g hg
    have hgx : (g : G ⧸ K) = x := (mem_filter.1 hg).2
    have h := orderOf_eq_mul_quotient K g
    have hmem := pow_orderOf_mem K g
    have h2 : orderOf (⟨_, hmem⟩ : K) ∣ p ^ a := hK ▸ orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk] at h2
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h2
    have h3 : orderOf g = orderOf x * p ^ j := by rw [h, hj, hgx]
    conv_lhs => arg 1; rw [h3, hW]
  rw [Finset.sum_congr rfl hWx, ← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (fiber_bound K hp hK x)

end Fitting

end PsiQ2
