import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.NatCard
import PsiQ2.General.ElementOrderSums

/-!
# An order-increasing bijection to the cyclic group (GT Brief 17, M1)

For a finite solvable group `X` and a cyclic group `Y` of the same order there
is a bijection `f : X ≃ Y` such that `orderOf g ∣ orderOf (f g)` for all `g`.
Consequently the sum over `X` of a function of the element order which is
monotone for divisibility is at most the corresponding sum over `Y`, with
equality only if the function agrees along `f`.

The existence of such a bijection for every finite group is a theorem of
M. Amiri (J. Pure Appl. Algebra 228 (2024), 107632); only the solvable case is
proved here, by a direct induction.  Unconditional.
-/

namespace PsiQ2

universe u v

/-- A nontrivial finite solvable group has a nontrivial normal subgroup of
prime exponent. -/
lemma exists_normal_pow_eq_one (X : Type u) [Group X] [Finite X] [Nontrivial X]
    (hsol : Group.IsSolvable X) :
    ∃ (p : ℕ) (N : Subgroup X), p.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧ ∀ x ∈ N, x ^ p = 1 := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries X n = ⊥ := hsol.solvable
  rcases hm : Nat.find hex with _ | m
  · have h0 := Nat.find_spec hex
    rw [hm, Subgroup.derivedSeries_zero] at h0
    exact absurd h0 top_ne_bot
  have h1 := Nat.find_spec hex
  rw [hm, Subgroup.derivedSeries_succ] at h1
  have h0 : Subgroup.derivedSeries X m ≠ ⊥ := Nat.find_min hex (by omega)
  set A := Subgroup.derivedSeries X m with hA
  have hAn : A.Normal := Subgroup.derivedSeries_normal X m
  have hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have h2 := Subgroup.commutator_mem_commutator hx hy
    rw [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2
  have hcard : Nat.card A ≠ 1 := fun h => h0 (Subgroup.card_eq_one.mp h)
  have hp := Nat.minFac_prime hcard
  set p := (Nat.card A).minFac with hpdef
  have : Fact p.Prime := ⟨hp⟩
  let N : Subgroup X :=
    { carrier := {x | x ∈ A ∧ x ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, ?_⟩
        rw [(show Commute x y from hcomm x hx y hy).mul_pow, hx', hy', one_mul]
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        exact ⟨inv_mem hx, by rw [inv_pow, hx', inv_one]⟩ }
  refine ⟨p, N, hp, ⟨?_⟩, ?_, fun x hx y hy => hcomm x hx.1 y hy.1, fun x hx => hx.2⟩
  · rintro x ⟨hx, hx'⟩ g
    exact ⟨hAn.conj_mem x hx g, by rw [conj_pow, hx', mul_one, mul_inv_cancel]⟩
  · intro hN
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p (Nat.minFac_dvd _)
    have hxN : (x : X) ∈ N :=
      ⟨x.2, by rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one, Subgroup.coe_one]⟩
    rw [hN, Subgroup.mem_bot, OneMemClass.coe_eq_one] at hxN
    rw [hxN, orderOf_one] at hx
    exact hp.one_lt.ne hx

/-- The fibre of `G → G ⧸ N` through `x₀` is in bijection with `N`. -/
def fiberEquivSubgroup {G : Type u} [Group G] (N : Subgroup G) (x₀ : G) :
    {x : G // (x : G ⧸ N) = x₀} ≃ N where
  toFun x := ⟨x₀⁻¹ * x.1, QuotientGroup.eq.mp x.2.symm⟩
  invFun n := ⟨x₀ * n.1, (QuotientGroup.eq.mpr (by simp)).symm⟩
  left_inv x := by simp
  right_inv n := by simp

/-- In a cyclic group with a subgroup `D` of order `p ^ e`, an element whose
image in the quotient has order `t` has order divisible by `t * p`, or it has
order `t` and `p ∤ t`. -/
lemma orderOf_eq_of_not_mul_dvd {Y : Type v} [Group Y] [Finite Y] [IsCyclic Y] {p e : ℕ}
    (hp : p.Prime) {D : Subgroup Y} [D.Normal] (hD : Nat.card D = p ^ e) (he : e ≠ 0) (y : Y)
    (hy : ¬ orderOf (y : Y ⧸ D) * p ∣ orderOf y) :
    orderOf y = orderOf (y : Y ⧸ D) ∧ ¬ p ∣ orderOf (y : Y ⧸ D) := by
  classical
  have hmem : ∀ y : Y, y ^ p ^ e = 1 → y ∈ D := by
    intro y hy
    have := Fintype.ofFinite Y
    have h1 : (D : Set Y).toFinset ⊆ Finset.univ.filter fun a : Y => a ^ p ^ e = 1 := by
      intro a ha
      rw [Set.mem_toFinset] at ha
      have h2 := pow_card_eq_one' (x := (⟨a, ha⟩ : D))
      rw [hD] at h2
      simpa using congrArg Subtype.val h2
    have h2 : (Finset.univ.filter fun a : Y => a ^ p ^ e = 1).card ≤ (D : Set Y).toFinset.card := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      refine (IsCyclic.card_pow_eq_one_le (pow_pos hp.pos e)).trans hD.ge
    have h3 := Finset.eq_of_subset_of_card_le h1 h2
    have h4 : y ∈ (D : Set Y).toFinset := by rw [h3]; simpa using hy
    simpa using h4
  have hdvd : orderOf (y : Y ⧸ D) ∣ orderOf y := orderOf_map_dvd (QuotientGroup.mk' D) y
  set t := orderOf (y : Y ⧸ D) with ht
  have hyt : y ^ t ∈ D := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ht, pow_orderOf_eq_one]
  obtain ⟨m, hm⟩ := hdvd
  have hmD : m ∣ p ^ e := by
    have h1 : (y ^ t) ^ p ^ e = 1 := by
      have h2 := pow_card_eq_one' (x := (⟨y ^ t, hyt⟩ : D))
      rw [hD] at h2
      simpa using congrArg Subtype.val h2
    rw [← pow_mul] at h1
    have h3 := orderOf_dvd_of_pow_eq_one h1
    rw [hm] at h3
    exact Nat.dvd_of_mul_dvd_mul_left (orderOf_pos _) h3
  have hm1 : m = 1 := by
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hmD
    rcases i with _ | i
    · exact pow_zero p
    · exact absurd (hm ▸ mul_dvd_mul_left t (dvd_pow_self p i.succ_ne_zero)) hy
  rw [hm1, mul_one] at hm
  refine ⟨hm, fun hpt => ?_⟩
  have hpos : 0 < t := orderOf_pos _
  have h1 : y ^ (t / p) ∈ D := by
    apply hmem
    rw [← pow_mul]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [pow_succ', ← mul_assoc, Nat.div_mul_cancel hpt, pow_mul, ← hm, pow_orderOf_eq_one,
      one_pow]
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow] at h1
  have h2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hpt) hp.pos)
    (orderOf_dvd_of_pow_eq_one h1)
  exact absurd (Nat.div_lt_self hpos hp.one_lt) (not_lt.mpr h2)

/-- In a cyclic group with a subgroup `D` of order `p ^ e`, a coset of order `t`
contains at most one element whose order is not divisible by `t * p`. -/
lemma eq_of_not_mul_dvd_orderOf {Y : Type v} [Group Y] [Finite Y] [IsCyclic Y] {p e : ℕ}
    (hp : p.Prime) {D : Subgroup Y} [D.Normal] (hD : Nat.card D = p ^ e) (he : e ≠ 0) {z w : Y}
    (hzw : (z : Y ⧸ D) = w) (hz : ¬ orderOf (z : Y ⧸ D) * p ∣ orderOf z)
    (hw : ¬ orderOf (w : Y ⧸ D) * p ∣ orderOf w) : z = w := by
  obtain ⟨hz1, hz2⟩ := orderOf_eq_of_not_mul_dvd hp hD he z hz
  obtain ⟨hw1, -⟩ := orderOf_eq_of_not_mul_dvd hp hD he w hw
  have hcomm : Commute z⁻¹ w := IsMulCommutative.is_comm.comm _ _
  have hd : z⁻¹ * w ∈ D := QuotientGroup.eq.mp hzw
  have h1 : (z⁻¹ * w) ^ p ^ e = 1 := by
    have h2 := pow_card_eq_one' (x := (⟨z⁻¹ * w, hd⟩ : D))
    rw [hD] at h2
    simpa using congrArg Subtype.val h2
  have h2 : (z⁻¹ * w) ^ orderOf (z : Y ⧸ D) = 1 := by
    rw [hcomm.mul_pow, inv_pow]
    nth_rw 1 [← hz1]
    rw [hzw, ← hw1, pow_orderOf_eq_one, pow_orderOf_eq_one, inv_one, one_mul]
  have h3 := Nat.eq_one_of_dvd_coprimes
    (((Nat.Prime.coprime_iff_not_dvd hp).mpr hz2).pow_left e)
    (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [orderOf_eq_one_iff, inv_mul_eq_one] at h3
  exact h3

/-- **M1.** For a finite solvable group `X` and a cyclic group `Y` of the same
order there is a bijection `f : X ≃ Y` with `orderOf g ∣ orderOf (f g)`. -/
theorem exists_equiv_orderOf_dvd (X : Type u) [Group X] [Finite X]
    (hsol : Group.IsSolvable X) (Y : Type v) [Group Y] [Finite Y] [IsCyclic Y]
    (hcard : Nat.card X = Nat.card Y) :
    ∃ f : X ≃ Y, ∀ g, orderOf g ∣ orderOf (f g) := by
  classical
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X Y with
  | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨(Finite.card_eq.mp hcard).some, fun g => ?_⟩
    rw [Subsingleton.elim g 1, orderOf_one]
    exact one_dvd _
  obtain ⟨p, N, hp, hN, hNbot, -, hNp⟩ := exists_normal_pow_eq_one X hsol
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he⟩ : ∃ e, Nat.card N = p ^ e := by
    rw [← IsPGroup.iff_card]
    exact fun x => ⟨1, by rw [pow_one]; exact Subtype.ext (hNp x x.2)⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hNbot (Subgroup.card_eq_one.mp (by rw [he, pow_zero]))
  -- the subgroup of `Y` of order `p ^ e`
  obtain ⟨D, hD⟩ : ∃ D : Subgroup Y, Nat.card D = p ^ e := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Y)
    have hdvd : p ^ e ∣ Nat.card Y := by
      rw [← he, ← hcard]
      exact Subgroup.card_subgroup_dvd_card N
    refine ⟨Subgroup.zpowers (g ^ (Nat.card Y / p ^ e)), ?_⟩
    rw [Nat.card_zpowers, orderOf_pow_of_dvd, hg, Nat.div_div_self hdvd Nat.card_pos.ne']
    · exact (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) (pow_pos hp.pos e)).ne'
    · rw [hg]
      exact Nat.div_dvd_of_dvd hdvd
  have hDn : D.Normal := ⟨fun n hn g => by
    rwa [IsMulCommutative.is_comm.comm g n, mul_assoc, mul_inv_cancel, mul_one]⟩
  have hYq : IsCyclic (Y ⧸ D) :=
    isCyclic_of_surjective (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)
  have hqcard : Nat.card (X ⧸ N) = Nat.card (Y ⧸ D) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
    rw [hcard, h2, hD, he] at h1
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e) h1).symm
  have hlt : Nat.card (X ⧸ N) < Nat.card X := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, he]
    exact lt_mul_of_one_lt_right Nat.card_pos (Nat.one_lt_pow he0 hp.one_lt)
  obtain ⟨fbar, hfbar⟩ := ih _ hlt (X ⧸ N) inferInstance (Y ⧸ D) hqcard rfl
  -- match each coset with its image
  have hfib : ∀ q : X ⧸ N, ∃ φ : {x : X // (x : X ⧸ N) = q} ≃ {y : Y // (y : Y ⧸ D) = fbar q},
      ∀ x, orderOf x.1 ∣ orderOf (φ x).1 := by
    intro q
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk_surjective (fbar x₀)
    rw [← hy₀]
    have hst : orderOf (x₀ : X ⧸ N) ∣ orderOf (y₀ : Y ⧸ D) := hy₀ ▸ hfbar x₀
    set s := orderOf (x₀ : X ⧸ N) with hs
    have hND : N ≃ D := (Finite.card_eq.mp (he.trans hD.symm)).some
    let φ₀ : {x : X // (x : X ⧸ N) = x₀} ≃ {y : Y // (y : Y ⧸ D) = y₀} :=
      ((fiberEquivSubgroup N x₀).trans hND).trans (fiberEquivSubgroup D y₀).symm
    have hup : ∀ x : {x : X // (x : X ⧸ N) = x₀}, orderOf x.1 ∣ s * p := by
      intro x
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul]
      apply hNp
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, x.2, hs, pow_orderOf_eq_one]
    by_cases hall : ∀ y : {y : Y // (y : Y ⧸ D) = y₀}, orderOf (y₀ : Y ⧸ D) * p ∣ orderOf y.1
    · exact ⟨φ₀, fun x => (hup x).trans ((mul_dvd_mul_right hst p).trans (hall _))⟩
    push Not at hall
    obtain ⟨z, hz⟩ := hall
    have hzt : orderOf (y₀ : Y ⧸ D) ∣ orderOf z.1 := by
      have := orderOf_map_dvd (QuotientGroup.mk' D) z.1
      rwa [QuotientGroup.mk'_apply, z.2] at this
    -- `p` does not divide `s`, so the coset of `x₀` has an element of order dividing `s`
    have hps : ¬ p ∣ s := by
      intro hps
      have hz' := (orderOf_eq_of_not_mul_dvd hp hD he0 z.1 (by rwa [z.2])).2
      rw [z.2] at hz'
      exact hz' (hps.trans hst)
    obtain ⟨h, hh⟩ : ∃ h : {x : X // (x : X ⧸ N) = x₀}, orderOf h.1 ∣ s := by
      -- a power `x₀ ^ (p * u)` with `p * u ≡ 1 (mod s)`
      obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_of_coprime 1
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps) (orderOf_pos _).ne'
      refine ⟨⟨x₀ ^ (p * u), ?_⟩, ?_⟩
      · rw [QuotientGroup.mk_pow]
        conv_rhs => rw [← pow_one (x₀ : X ⧸ N)]
        exact pow_eq_pow_iff_modEq.mpr hu.2
      · apply orderOf_dvd_of_pow_eq_one
        rw [← pow_mul, mul_right_comm, mul_comm p s, mul_assoc, ← mul_assoc, pow_mul]
        exact (congrArg (· ^ u) (orderOf_dvd_iff_pow_eq_one.mp (hup ⟨x₀, rfl⟩))).trans (one_pow u)
    refine ⟨φ₀.trans (Equiv.swap (φ₀ h) z), fun x => ?_⟩
    by_cases hx : x = h
    · subst hx
      rw [Equiv.trans_apply, Equiv.swap_apply_left]
      exact hh.trans (hst.trans hzt)
    · refine (hup x).trans ((mul_dvd_mul_right hst p).trans ?_)
      by_contra hcon
      apply hx
      have h1 := eq_of_not_mul_dvd_orderOf hp hD he0
        (z := ((φ₀.trans (Equiv.swap (φ₀ h) z)) x).1) (w := z.1)
        (by rw [((φ₀.trans (Equiv.swap (φ₀ h) z)) x).2, z.2])
        (by rw [((φ₀.trans (Equiv.swap (φ₀ h) z)) x).2]; exact hcon)
        (by rw [z.2]; exact hz)
      have h2 : (φ₀.trans (Equiv.swap (φ₀ h) z)) x = (φ₀.trans (Equiv.swap (φ₀ h) z)) h := by
        rw [Subtype.ext h1, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.injective _ h2
  choose φ hφ using hfib
  refine ⟨((Equiv.sigmaFiberEquiv fun x : X => (x : X ⧸ N)).symm.trans
    (Equiv.sigmaCongr fbar φ)).trans (Equiv.sigmaFiberEquiv fun y : Y => (y : Y ⧸ D)), ?_⟩
  intro g
  exact hφ (g : X ⧸ N) ⟨g, rfl⟩

/-- **Consequence of M1.** Let `F` be monotone for divisibility on the divisors
of `|X|`.  The sum of `F (orderOf g)` over a finite solvable group `X` is at
most the sum over the cyclic group `Y` of the same order; and one bijection
`f : X ≃ Y` with `orderOf g ∣ orderOf (f g)` serves for every `F`, so that
equality of the sums forces `F (orderOf g) = F (orderOf (f g))` for all `g`. -/
theorem exists_equiv_sum_orderOf_le (X : Type u) [Group X] [Fintype X]
    (hsol : Group.IsSolvable X) (Y : Type v) [Group Y] [Fintype Y] [IsCyclic Y]
    (hcard : Nat.card X = Nat.card Y) :
    ∃ f : X ≃ Y, (∀ g, orderOf g ∣ orderOf (f g)) ∧
      ∀ F : ℕ → ℚ, (∀ a b, a ∣ b → b ∣ Nat.card X → F a ≤ F b) →
        ∑ g : X, F (orderOf g) ≤ ∑ y : Y, F (orderOf y) ∧
          (∑ g : X, F (orderOf g) = ∑ y : Y, F (orderOf y) →
            ∀ g, F (orderOf g) = F (orderOf (f g))) := by
  obtain ⟨f, hf⟩ := exists_equiv_orderOf_dvd X hsol Y hcard
  refine ⟨f, hf, fun F hF => ?_⟩
  have hle : ∀ g ∈ Finset.univ, F (orderOf g) ≤ F (orderOf (f g)) := fun g _ =>
    hF _ _ (hf g) (hcard ▸ orderOf_dvd_natCard (f g))
  rw [← Equiv.sum_comp f fun y => F (orderOf y)]
  exact ⟨Finset.sum_le_sum hle, fun h g =>
    (Finset.sum_eq_sum_iff_of_le hle).mp h g (Finset.mem_univ g)⟩

/-- The sum of `F (orderOf y)` over a cyclic group, as a sum over divisors. -/
lemma sum_orderOf_cyclic (Y : Type v) [Group Y] [Fintype Y] [IsCyclic Y] (F : ℕ → ℚ) :
    ∑ y : Y, F (orderOf y) = ∑ d ∈ (Nat.card Y).divisors, (Nat.totient d : ℚ) * F d := by
  classical
  have hmaps : ∀ y ∈ (Finset.univ : Finset Y), orderOf y ∈ (Nat.card Y).divisors := fun y _ =>
    Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard y, Nat.card_pos.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const,
    nsmul_eq_mul, IsCyclic.card_orderOf_eq_totient]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.dvd_of_mem_divisors hd

/-- The inequality of M1 in the form used for `ψ`: a function of the element
order which is monotone for divisibility has at most the sum it has on the
cyclic group of the same order. -/
theorem sum_orderOf_le_sum_divisors (X : Type u) [Group X] [Fintype X]
    (hsol : Group.IsSolvable X) (F : ℕ → ℚ)
    (hF : ∀ a b, a ∣ b → b ∣ Nat.card X → F a ≤ F b) :
    ∑ g : X, F (orderOf g) ≤ ∑ d ∈ (Nat.card X).divisors, (Nat.totient d : ℚ) * F d := by
  have : NeZero (Nat.card X) := ⟨Nat.card_pos.ne'⟩
  have hc : Nat.card (Multiplicative (ZMod (Nat.card X))) = Nat.card X := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨f, -, h⟩ := exists_equiv_sum_orderOf_le X hsol (Multiplicative (ZMod (Nat.card X)))
    hc.symm
  refine (h F hF).1.trans_eq ?_
  rw [sum_orderOf_cyclic, hc]

end PsiQ2
