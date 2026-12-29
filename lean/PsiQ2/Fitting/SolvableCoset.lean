import PsiQ2.Fitting.PsiFit
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.PGroup

/-!
# The coset bound for a solvable normal subgroup (GT Brief 20)

`Fitting.sum_fiber_le_of_isSolvable`: if `K` is a solvable normal subgroup of a finite group
`G`, the orders of the elements of a coset `x` of `K` sum to at most
`orderOf x * epsProd |K| (orderOf x)`. For cyclic `K` this is the bound of
`Fitting.fiber_bound` and `Fitting.sum_le_of_cyclic`. Unconditional.
-/

namespace PsiQ2

open Finset

universe u

namespace Fitting

/-- The product of weights may be taken over any larger set of indices. -/
lemma epsProd_eq_prod_of_subset {n : ℕ} {U : Finset ℕ} (h : n.primeFactors ⊆ U) (t : ℕ) :
    epsProd n t = ∏ q ∈ U, eps q (n.factorization q) t := by
  unfold epsProd
  refine Finset.prod_subset h fun q _ hq => ?_
  have : n.factorization q = 0 :=
    Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
  rw [this]; unfold eps; split_ifs <;> simp [psiC_one]

lemma psiC_prime_pow_le {p : ℕ} (hp : p.Prime) (a : ℕ) : psiC (p ^ a) ≤ p ^ (2 * a + 1) := by
  have h := psiC_prime_pow hp a
  have h1 : 1 ≤ p ^ (2 * a + 1) := Nat.one_le_pow _ _ hp.pos
  nlinarith [hp.two_le]

lemma psiC_step {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (a : ℕ) :
    psiC (p ^ a) + (p ^ b - 1) * p ^ (2 * a + 1) ≤ psiC (p ^ (a + b)) := by
  obtain ⟨B, hB⟩ : ∃ B, p ^ b = B + 1 := ⟨p ^ b - 1, by have := Nat.one_le_pow b p hp.pos; omega⟩
  have hpB : p ≤ B + 1 := hB ▸ Nat.le_self_pow hb p
  have h1 := psiC_prime_pow hp a
  have h2 := psiC_prime_pow hp (a + b)
  have h3 : p ^ (2 * (a + b) + 1) = p ^ (2 * a + 1) * (B + 1) ^ 2 := by
    rw [← hB, ← pow_mul, ← pow_add]; ring_nf
  rw [h3] at h2
  rw [hB, Nat.add_sub_cancel]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos p)
  rw [Nat.succ_eq_add_one, h2, mul_add, h1]
  have h4 : (p + 1) * B ≤ (B + 2) * B := Nat.mul_le_mul_right _ (by omega)
  have h5 := Nat.mul_le_mul_left (p ^ (2 * a + 1)) h4
  nlinarith

/-- One elementary abelian step of the coset bound. -/
lemma sum_fiber_step {Y Q : Type*} [Group Y] [Fintype Y] [Group Q] [DecidableEq Q] (f : Y →* Q)
    {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hker : Nat.card f.ker = p ^ b)
    (hexp : ∀ k ∈ f.ker, k ^ p = 1) {m : ℕ} (hm : m ≠ 0) (x : Q) :
    ∑ y with f y = x, orderOf y * epsProd m (orderOf y)
      ≤ orderOf x * epsProd (m * p ^ b) (orderOf x) := by
  classical
  by_cases hne : ∃ y₀, f y₀ = x
  swap
  · rw [Finset.filter_eq_empty_iff.2 fun y _ hy => hne ⟨y, hy⟩]; simp
  obtain ⟨y₀, hy₀⟩ := hne
  set t := orderOf x with ht
  set a := m.factorization p with ha
  set U := insert p m.primeFactors with hU
  have hpU : p ∈ U := Finset.mem_insert_self _ _
  set R := ∏ q ∈ U.erase p, eps q (m.factorization q) t with hR
  have hpb : p ^ b ≠ 0 := (pow_pos hp.pos b).ne'
  have hE1 : ∀ s, epsProd m s = eps p a s * ∏ q ∈ U.erase p, eps q (m.factorization q) s :=
    fun s => by
      rw [epsProd_eq_prod_of_subset (Finset.subset_insert p _), ← Finset.mul_prod_erase _ _ hpU]
  have hE2 : epsProd (m * p ^ b) t = eps p (a + b) t * R := by
    have hsub : (m * p ^ b).primeFactors ⊆ U := by
      rw [Nat.primeFactors_mul hm hpb, Nat.primeFactors_prime_pow hb hp]
      intro q hq
      rcases Finset.mem_union.1 hq with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [Finset.mem_singleton.1 h]; exact hpU
    rw [epsProd_eq_prod_of_subset hsub, ← Finset.mul_prod_erase _ _ hpU,
      Nat.factorization_mul hm hpb]
    congr 1
    · rw [Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
    · refine Finset.prod_congr rfl fun q hq => ?_
      rw [Finsupp.add_apply, hp.factorization_pow,
        Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hq), add_zero]
  -- orders in the fibre
  have hord : ∀ y, f y = x → orderOf y = t ∨ orderOf y = t * p := by
    intro y hy
    have h1 : t ∣ orderOf y := by rw [ht, ← hy]; exact orderOf_map_dvd f y
    have h2 : y ^ t ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_pow, hy, ht, pow_orderOf_eq_one]
    have h3 : orderOf y ∣ t * p := orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact hexp _ h2)
    obtain ⟨c, hc⟩ := h1
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => (orderOf_pos y).ne' (by rw [hc, h, zero_mul])
    rw [hc] at h3
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mul_dvd_mul_left ht0 h3) with h | h
    · left; rw [hc, h, mul_one]
    · right; rw [hc, h]
  have hRp : ∏ q ∈ U.erase p, eps q (m.factorization q) (t * p) = R := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hqm : q ∈ m.primeFactors :=
      (Finset.mem_insert.1 (Finset.mem_of_mem_erase hq)).resolve_left hqp
    simpa using eps_mul_prime (j := 1) (a := m.factorization q) (t := t)
      (Nat.prime_of_mem_primeFactors hqm) hp hqp
  have hterm_p : t * p * epsProd m (t * p) = t * p ^ (2 * a + 1) * R := by
    rw [hE1, hRp]; unfold eps; rw [ite_eq_left (Dvd.intro_left t rfl)]; ring
  have hterm_t : t * epsProd m t ≤ t * p ^ (2 * a + 1) * R := by
    rw [hE1, ← hR, ← mul_assoc]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
    unfold eps; split_ifs
    · exact Nat.pow_le_pow_right hp.pos (by omega)
    · exact psiC_prime_pow_le hp a
  have hterm : ∀ y ∈ univ.filter (fun y => f y = x),
      orderOf y * epsProd m (orderOf y) ≤ t * p ^ (2 * a + 1) * R := by
    intro y hy
    rcases hord y (Finset.mem_filter.1 hy).2 with h | h <;> rw [h]
    · exact hterm_t
    · exact hterm_p.le
  have hcard : #{y | f y = x} = p ^ b := by
    rw [← hker, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun y _ => y₀⁻¹ * y) (fun y hy => ?_) (fun _ _ _ _ h => mul_left_cancel h)
      (fun k hk => ⟨y₀ * k, ?_, by simp⟩)
    · have := (Finset.mem_filter.1 hy).2
      simp [MonoidHom.mem_ker, this, hy₀]
    · have : f k = 1 := (Finset.mem_filter.1 hk).2
      simp [this, hy₀]
  rw [hE2]
  by_cases hpt : p ∣ t
  · calc _ ≤ #{y | f y = x} • (t * p ^ (2 * a + 1) * R) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = t * p ^ (2 * a + 1 + b) * R := by rw [hcard, smul_eq_mul, pow_add _ (2 * a + 1) b]; ring
      _ ≤ t * (eps p (a + b) t * R) := by
          rw [← mul_assoc]
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          unfold eps; rw [ite_eq_left hpt]
          exact Nat.pow_le_pow_right hp.pos (by omega)
  · -- an element of order exactly `t`
    obtain ⟨s, hs1, hs2⟩ := Nat.chineseRemainder ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt) 0 1
    have hy₁ : f (y₀ ^ s) = x := by
      rw [map_pow, hy₀]
      have := pow_eq_pow_iff_modEq.2 (show s ≡ 1 [MOD orderOf x] from hs2)
      rw [this, pow_one]
    have ho : orderOf (y₀ ^ s) = t := by
      refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
      · obtain ⟨c, hc⟩ := (Nat.modEq_zero_iff_dvd).1 hs1
        have h2 : y₀ ^ t ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_pow, hy₀, ht, pow_orderOf_eq_one]
        rw [← pow_mul, mul_comm, pow_mul, hc, pow_mul, hexp _ h2, one_pow]
      · rw [ht, ← hy₁]; exact orderOf_map_dvd f _
    have hmem : y₀ ^ s ∈ univ.filter (fun y => f y = x) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₁⟩
    rw [← Finset.add_sum_erase _ _ hmem, ho]
    have h1 : t * epsProd m t = t * psiC (p ^ a) * R := by
      rw [hE1, ← hR]; unfold eps; rw [ite_eq_right hpt]; ring
    calc _ ≤ t * psiC (p ^ a) * R + (p ^ b - 1) * (t * p ^ (2 * a + 1) * R) := by
          refine Nat.add_le_add h1.le ?_
          refine (Finset.sum_le_card_nsmul _ _ _ fun y hy =>
            hterm y (Finset.mem_of_mem_erase hy)).trans (le_of_eq ?_)
          rw [Finset.card_erase_of_mem hmem, hcard, smul_eq_mul]
      _ = t * R * (psiC (p ^ a) + (p ^ b - 1) * p ^ (2 * a + 1)) := by ring
      _ ≤ t * R * psiC (p ^ (a + b)) := Nat.mul_le_mul_left _ (psiC_step hp hb a)
      _ = _ := by unfold eps; rw [ite_eq_right hpt]; ring

/-- A non-trivial solvable normal subgroup `K` contains a smaller normal subgroup `N` of the
whole group that contains all `p`-th powers of `K`, for some prime `p`. -/
lemma exists_normal_lt_pow_mem {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : Group.IsSolvable K) (hne : K ≠ ⊥) :
    ∃ (p : ℕ) (N : Subgroup G), p.Prime ∧ N.Normal ∧ N < K ∧ ∀ k ∈ K, k ^ p ∈ N := by
  have hnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hne
  have hA : Nontrivial (Group.Abelianization K) := by
    have h := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := K)
    exact QuotientGroup.nontrivial_iff.2 h.ne
  have hAf : Finite (Group.Abelianization K) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective (s := _root_.commutator K))
  obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd
    (Finite.one_lt_card_iff_nontrivial.2 hA).ne'
  have : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.normalClosure {g : G | ∃ k ∈ K, k ^ p = g}
  have hNK : N ≤ K := Subgroup.normalClosure_le_normal (by
    rintro _ ⟨k, hk, rfl⟩; exact K.pow_mem hk p)
  refine ⟨p, N, hp, Subgroup.normalClosure_normal, lt_of_le_of_ne hNK fun h => ?_,
    fun k hk => Subgroup.subset_normalClosure ⟨k, hk, rfl⟩⟩
  -- otherwise every element of the abelianization is a `p`-th power
  let P : Subgroup (Group.Abelianization K) := (powMonoidHom p).range
  have hle : N ≤ (P.comap Group.Abelianization.of).map K.subtype := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨_, ⟨k, hk, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hg
    obtain ⟨c, rfl⟩ := isConj_iff.1 hconj
    have hc : c * k * c⁻¹ ∈ K := ‹K.Normal›.conj_mem k hk c
    refine ⟨(⟨_, hc⟩ : K) ^ p, ?_, by simp [conj_pow]⟩
    exact ⟨Group.Abelianization.of ⟨_, hc⟩, (map_pow _ _ _).symm⟩
  have hsurj : Function.Surjective (powMonoidHom p : Group.Abelianization K →* Group.Abelianization K) := by
    intro z
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨k', hk', hkk⟩ := hle (h.symm ▸ k.2 : (k : G) ∈ N)
    have : k' = k := Subtype.ext hkk
    exact this ▸ hk'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpA
  have hinj := Finite.injective_iff_surjective.2 hsurj
  have hz1 : z = 1 := hinj (by simp [← hz, pow_orderOf_eq_one])
  rw [hz1, orderOf_one] at hz
  exact hp.one_lt.ne hz

/-- The coset bound for a homomorphism with solvable kernel. -/
theorem sum_fiber_le_of_ker {G : Type u} [Group G] [Fintype G] (s : ℕ) :
    ∀ (Q : Type u) [Group Q] [DecidableEq Q] (f : G →* Q), Group.IsSolvable f.ker →
      Nat.card f.ker = s → ∀ x : Q,
        ∑ g with f g = x, orderOf g ≤ orderOf x * epsProd s (orderOf x) := by
  classical
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro Q _ _ f hsol hs x
  by_cases hbot : f.ker = ⊥
  · have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).1 hbot
    have hs1 : s = 1 := by rw [← hs, hbot, Subgroup.card_bot]
    have hle : ∑ g with f g = x, orderOf g ≤ ∑ g with f g = x, orderOf x :=
      Finset.sum_le_sum fun g hg => by
        rw [← (Finset.mem_filter.1 hg).2, orderOf_injective f hinj]
    have hc : #{g | f g = x} ≤ 1 := Finset.card_le_one.2 fun g hg h hh =>
      hinj ((Finset.mem_filter.1 hg).2.trans (Finset.mem_filter.1 hh).2.symm)
    refine hle.trans ?_
    rw [Finset.sum_const, smul_eq_mul, hs1]
    simpa [epsProd] using Nat.mul_le_mul_right (orderOf x) hc
  obtain ⟨p, N, hp, hN, hlt, hpow⟩ := exists_normal_lt_pow_mem f.ker hsol hbot
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' N
  have hπ : π.ker = N := QuotientGroup.ker_mk' N
  let f' : G ⧸ N →* Q := QuotientGroup.lift N f hlt.le
  have hf' : ∀ g, f' (π g) = f g := fun g => rfl
  have hkf' : f'.ker = f.ker.map π := by
    ext y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    constructor
    · intro h; exact ⟨g, h, rfl⟩
    · rintro ⟨k, hk, hkg⟩
      rw [← hkg]; exact hk
  have hexp : ∀ y ∈ f'.ker, y ^ p = 1 := by
    rw [hkf']
    rintro _ ⟨k, hk, rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (hpow k hk)
  obtain ⟨b, hb⟩ : ∃ b, Nat.card f'.ker = p ^ b :=
    IsPGroup.iff_card.1 fun y => ⟨1, Subtype.ext (by simpa using hexp y y.2)⟩
  have hcard : Nat.card N * p ^ b = s := by
    have h1 := Subgroup.relIndex_mul_card N f.ker
    rw [inf_eq_left.2 hlt.le, hs] at h1
    have h2 : N.relIndex f.ker = Nat.card f'.ker := by
      rw [hkf', ← Subgroup.relIndex_ker (f := π), hπ]
    rw [← hb, ← h2, mul_comm]; exact h1
  have hNs : Nat.card N < s := hs ▸ Set.ncard_lt_ncard (s := (N : Set G)) (t := (f.ker : Set G)) hlt
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [pow_zero, mul_one] at hcard; omega
  have hNsol : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hlt.le)
  have hstep : ∀ y : G ⧸ N, ∑ g with π g = y, orderOf g
      ≤ orderOf y * epsProd (Nat.card N) (orderOf y) :=
    ih _ hNs (G ⧸ N) π (by rw [hπ]; exact hNsol) (by rw [hπ])
  calc ∑ g with f g = x, orderOf g
      = ∑ y with f' y = x, ∑ g with π g = y, orderOf g := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun g => f g = x) (g := π) (t := univ.filter fun y => f' y = x)
          (fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hg).2⟩)]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun g _ => ?_) fun _ _ => rfl
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [← hf', h]; exact (Finset.mem_filter.1 hy).2, h⟩
    _ ≤ ∑ y with f' y = x, orderOf y * epsProd (Nat.card N) (orderOf y) :=
        Finset.sum_le_sum fun y _ => hstep y
    _ ≤ orderOf x * epsProd (Nat.card N * p ^ b) (orderOf x) :=
        sum_fiber_step f' hp hb0 hb hexp Nat.card_pos.ne' x
    _ = _ := by rw [hcard]

/-- **Lemma 1.** The orders over a coset `x` of a solvable normal subgroup `K` sum to at most
`orderOf x * epsProd |K| (orderOf x)`. -/
theorem sum_fiber_le_of_isSolvable {G : Type u} [Group G] [Fintype G] (K : Subgroup G) [K.Normal]
    (hK : Group.IsSolvable K) [DecidableEq (G ⧸ K)] (x : G ⧸ K) :
    ∑ g with ((g : G) : G ⧸ K) = x, orderOf g
      ≤ orderOf x * epsProd (Nat.card K) (orderOf x) :=
  sum_fiber_le_of_ker (Nat.card K) (G ⧸ K) (QuotientGroup.mk' K)
    (by rw [QuotientGroup.ker_mk']; exact hK) (by rw [QuotientGroup.ker_mk']) x

end Fitting

end PsiQ2
