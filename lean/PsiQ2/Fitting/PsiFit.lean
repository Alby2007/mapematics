import PsiQ2.Fitting.Metanilpotent
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ψ′(G) > 67/301` forces Fitting length at most two (GT Brief 19)

`metanilpotent_of_psi` is **conditional**: it takes as a named hypothesis
`Classification`, the list of element-order spectra of the finite groups that have a
cyclic core-free subgroup of index at most 14 and are not metanilpotent. That list was
computed with GAP and is not proved in Lean. Everything else in this file is
unconditional.

Here `67/301 = ψ′(S₄)`. The proof takes an element of large order, divides out a normal
cyclic Sylow subgroup or the core of the cyclic subgroup it generates, and bounds the
order sum by a weighted sum over the quotient.
-/

namespace PsiQ2

open Finset

namespace Fitting

/-! ## The coset bound for every cyclic normal subgroup -/

/-- The product of the weights `eps` over the primes dividing `n`. -/
noncomputable def epsProd (n t : ℕ) : ℕ := ∏ p ∈ n.primeFactors, eps p (n.factorization p) t

lemma eps_mul_prime {p q a t j : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    eps p a (t * q ^ j) = eps p a t := by
  have : p ∣ t * q ^ j ↔ p ∣ t := by
    constructor
    · intro hd
      rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
      · exact h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h1)) h
    · exact fun h1 => dvd_mul_of_dvd_left h1 _
  unfold eps
  simp only [this]

theorem sum_le_of_cyclic (s : ℕ) : ∀ (G : Type*) [Group G] [Fintype G] (K : Subgroup G) [K.Normal]
    [IsCyclic K] [Fintype (G ⧸ K)], Nat.card K = s → ∀ (W : ℕ → ℕ),
    (∀ q ∈ s.primeFactors, ∀ m j, W (m * q ^ j) = W m) →
    ∑ g : G, W (orderOf g) * orderOf g
      ≤ ∑ x : G ⧸ K, W (orderOf x) * (orderOf x * epsProd s (orderOf x)) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro G _ _ K _ _ _ hs W hW
  classical
  have hs0 : s ≠ 0 := hs ▸ Nat.card_pos.ne'
  by_cases hs1 : s = 1
  · have hK : K = ⊥ := Subgroup.eq_bot_of_card_eq K (hs.trans hs1)
    subst hK
    have e : (G ⧸ (⊥ : Subgroup G)) ≃* G := QuotientGroup.quotientBot
    refine le_of_eq (Fintype.sum_equiv e.symm.toEquiv _ _ fun g => ?_)
    have : orderOf (e.symm g) = orderOf g := MulEquiv.orderOf_eq e.symm g
    simp [this, epsProd, hs1]
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1
  have : Fact p.Prime := ⟨hp⟩
  have hpmem : p ∈ s.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hps, hs0⟩
  set a := s.factorization p with ha
  obtain ⟨Q⟩ : Nonempty (Sylow p K) := inferInstance
  let _ := IsCyclic.commGroup (α := K)
  have : (Q : Subgroup K).Characteristic := Sylow.characteristic_of_normal Q inferInstance
  set P : Subgroup G := (Q : Subgroup K).map K.subtype with hPdef
  have hPn : P.Normal := ConjAct.normal_of_characteristic_of_normal
  have hPK : P ≤ K := Subgroup.map_subtype_le _
  have hPcard : Nat.card P = p ^ a := by
    rw [hPdef, Subgroup.card_map_of_injective K.subtype_injective, Sylow.card_eq_multiplicity, hs]
  have : IsCyclic P := Subgroup.isCyclic_of_le hPK
  set K' : Subgroup (G ⧸ P) := K.map (QuotientGroup.mk' P) with hK'def
  have : K'.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective P)
  have : IsCyclic K' :=
    isCyclic_of_surjective ((QuotientGroup.mk' P).subgroupMap K)
      ((QuotientGroup.mk' P).subgroupMap_surjective K)
  have e := QuotientGroup.quotientQuotientEquivQuotient P K hPK
  -- cardinality of `K / P`
  have hcard : p ^ a * Nat.card K' = s := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup P
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup K'
    have h4 : Nat.card ((G ⧸ P) ⧸ K') = Nat.card (G ⧸ K) := Nat.card_congr e.toEquiv
    rw [h4] at h3
    rw [hPcard] at h1
    rw [hs] at h2
    have hpos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc Nat.card (G ⧸ K) * (p ^ a * Nat.card K')
        = (Nat.card (G ⧸ K) * Nat.card K') * p ^ a := by ring
      _ = Nat.card G := by rw [← h3, ← h1]
      _ = Nat.card (G ⧸ K) * s := h2
  have ha0 : a ≠ 0 := (hp.factorization_pos_of_dvd hs0 hps).ne'
  have hr : Nat.card K' = s / p ^ a :=
    (Nat.div_eq_of_eq_mul_right (pow_pos hp.pos a) hcard.symm).symm
  set r := Nat.card K' with hrdef
  have hr0 : r ≠ 0 := Nat.card_pos.ne'
  have hrs : r < s := by
    rw [← hcard]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr0) (Nat.one_lt_pow ha0 hp.one_lt)
  have hrpf : r.primeFactors = s.primeFactors.erase p := by
    rw [hr, ha, ← Nat.support_factorization, ← Nat.support_factorization,
      Nat.factorization_ordCompl, Finsupp.support_erase]
  have hrfac : ∀ q ∈ r.primeFactors, r.factorization q = s.factorization q := by
    intro q hq
    rw [hrpf] at hq
    rw [hr, ha, Nat.factorization_ordCompl, Finsupp.erase_ne (Finset.ne_of_mem_erase hq)]
  have hE : ∀ t, epsProd s t = eps p a t * epsProd r t := by
    intro t
    unfold epsProd
    rw [← Finset.mul_prod_erase _ _ hpmem, hrpf, ha]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [hrfac q (hrpf ▸ hq)]
  -- first step: divide out `P`
  have step1 := sum_le_of_pSubgroup P hp hPcard W (hW p hpmem)
  -- second step: induction in `G / P`
  have hW' : ∀ q ∈ r.primeFactors, ∀ m j,
      W (m * q ^ j) * eps p a (m * q ^ j) = W m * eps p a m := by
    intro q hq m j
    rw [hrpf] at hq
    have hqs := Finset.mem_of_mem_erase hq
    rw [hW q hqs, eps_mul_prime hp (Nat.prime_of_mem_primeFactors hqs)
      (Finset.ne_of_mem_erase hq).symm]
  have step2 := ih r hrs (G ⧸ P) K' rfl (fun t => W t * eps p a t) hW'
  refine step1.trans ?_
  calc ∑ x : G ⧸ P, W (orderOf x) * (orderOf x * eps p a (orderOf x))
      = ∑ x : G ⧸ P, (W (orderOf x) * eps p a (orderOf x)) * orderOf x :=
        Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y : (G ⧸ P) ⧸ K', (W (orderOf y) * eps p a (orderOf y)) *
          (orderOf y * epsProd r (orderOf y)) :=
        step2
    _ = ∑ x : G ⧸ K, W (orderOf x) * (orderOf x * epsProd s (orderOf x)) := by
        refine Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
        have : orderOf (e y) = orderOf y := MulEquiv.orderOf_eq e y
        simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, this, hE]
        ring

theorem psi_le {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [K.Normal] [IsCyclic K]
    [Fintype (G ⧸ K)] :
    psi G ≤ ∑ x : G ⧸ K, orderOf x * epsProd (Nat.card K) (orderOf x) := by
  have h := sum_le_of_cyclic (Nat.card K) G K rfl (fun _ => 1) (by simp)
  simpa [psi] using h

/-! ## The finite classification, a named hypothesis -/

/-- The element-order spectrum of `S₄`, as pairs (order, number of elements). -/
def spectrumPermFour : List (ℕ × ℕ) := [(1,1),(2,9),(3,8),(4,6)]

/-- Element-order spectra of `S₄`, `C₂ × S₄`, `A₄ ⋊ C₄`, `A₅` and `((C₄ × C₄) ⋊ C₃) ⋊ C₂`. -/
def spectra : List (List (ℕ × ℕ)) :=
  [spectrumPermFour,
   [(1,1),(2,19),(3,8),(4,12),(6,8)],
   [(1,1),(2,7),(3,8),(4,24),(6,8)],
   [(1,1),(2,15),(3,20),(5,24)],
   [(1,1),(2,15),(3,32),(4,24),(8,24)]]

/-- The multiset of element orders described by a spectrum. -/
def expand (L : List (ℕ × ℕ)) : Multiset ℕ :=
  (L.map fun x => Multiset.replicate x.2 x.1).sum

lemma card_expand (L : List (ℕ × ℕ)) : Multiset.card (expand L) = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [expand]
  | cons x L ih =>
    have : expand (x :: L) = Multiset.replicate x.2 x.1 + expand L := by simp [expand]
    rw [this, Multiset.card_add, ih]; simp

lemma sum_map_expand (L : List (ℕ × ℕ)) (f : ℕ → ℚ) :
    ((expand L).map f).sum = (L.map fun x => (x.2 : ℚ) * f x.1).sum := by
  induction L with
  | nil => simp [expand]
  | cons x L ih =>
    have : expand (x :: L) = Multiset.replicate x.2 x.1 + expand L := by simp [expand]
    rw [this, Multiset.map_add, Multiset.sum_add, ih]; simp

end Fitting

/-- **Named hypothesis, not proved in Lean.** A finite group with a cyclic core-free
subgroup of index at most 14 that is not metanilpotent has one of the five element-order
spectra in `Fitting.spectra`. Equivalently, this lists the transitive permutation groups
of degree at most 14 with cyclic point stabiliser that are not metanilpotent. It was
computed with GAP's library of transitive groups. -/
def Classification : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (C : Subgroup H), IsCyclic C → C.normalCore = ⊥ →
    C.index ≤ 14 → ¬ Metanilpotent H →
      ∃ L ∈ Fitting.spectra, (univ : Finset H).val.map orderOf = Fitting.expand L

namespace Fitting

/-! ## Elementary estimates -/

lemma prime_prod_bound (N : ℕ) (hN : 15 ≤ N) :
    301 * ∏ q ∈ Nat.primesBelow (N + 1), (q + 1) ≤ 67 * N * ∏ q ∈ Nat.primesBelow (N + 1), q := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h : Nat.primesBelow 16 = {2, 3, 5, 7, 11, 13} := by decide
    rw [h]; decide
  | succ N hN ih =>
    rw [Nat.primesBelow_succ (N + 1)]
    split_ifs with hp
    · rw [Finset.prod_insert (Nat.notMem_primesBelow (N + 1)),
        Finset.prod_insert (Nat.notMem_primesBelow (N + 1))]
      calc 301 * ((N + 1 + 1) * ∏ q ∈ Nat.primesBelow (N + 1), (q + 1))
          = (N + 2) * (301 * ∏ q ∈ Nat.primesBelow (N + 1), (q + 1)) := by ring
        _ ≤ (N + 2) * (67 * N * ∏ q ∈ Nat.primesBelow (N + 1), q) := Nat.mul_le_mul_left _ ih
        _ = 67 * (N * (N + 2)) * ∏ q ∈ Nat.primesBelow (N + 1), q := by ring
        _ ≤ 67 * ((N + 1) * (N + 1)) * ∏ q ∈ Nat.primesBelow (N + 1), q :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
        _ = 67 * (N + 1) * ((N + 1) * ∏ q ∈ Nat.primesBelow (N + 1), q) := by ring
    · refine ih.trans (Nat.mul_le_mul_right _ (by omega))

/-- `n² ∏ p < psiC n ∏ (p + 1)` for `n > 1`, over the primes `p` dividing `n`. -/
lemma sq_mul_prod_lt {n : ℕ} (hn : 1 < n) :
    n ^ 2 * ∏ p ∈ n.primeFactors, p < psiC n * ∏ p ∈ n.primeFactors, (p + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hnp : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hlt : ∀ p ∈ n.primeFactors, (p ^ n.factorization p) ^ 2 * p
      < psiC (p ^ n.factorization p) * (p + 1) := fun p hp => by
    have h := psiC_prime_pow (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
    rw [mul_comm (psiC _), h, ← pow_mul, pow_succ, mul_comm (n.factorization p)]
    exact Nat.lt_succ_self _
  conv_lhs => arg 1; rw [hnp]
  rw [psiC_eq_prod_primeFactors hn0, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp => ?_) hlt (Nat.nonempty_primeFactors.2 hn)
  have := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

/-! ## The five cases -/

/-- upper bound for `eps p a t / psiC (p^(a+b))` -/
noncomputable def factorBound (p b : ℕ) (z : Bool) (t : ℕ) : ℚ :=
  if z then 1 / psiC (p ^ b)
  else if p ∣ t then (p + 1) / p ^ (2 * b + 1)
  else psiC p / psiC (p ^ (b + 1))

lemma eps_le_factorBound {p : ℕ} (hp : p.Prime) (a b t : ℕ) :
    (eps p a t : ℚ) ≤ factorBound p b (decide (a = 0)) t * psiC (p ^ (a + b)) := by
  have hpos : ∀ k, (0 : ℚ) < psiC (p ^ k) := fun k => by
    exact_mod_cast psiC_pos (pow_pos hp.pos k).ne'
  have hq : ∀ k, ((p : ℚ) + 1) * psiC (p ^ k) = (p : ℚ) ^ (2 * k + 1) + 1 := fun k => by
    exact_mod_cast psiC_prime_pow hp k
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℚ) < p := by linarith
  unfold factorBound
  by_cases ha : a = 0
  · subst ha
    have : eps p 0 t = 1 := by
      unfold eps; split_ifs <;> simp [psiC_one]
    rw [this, zero_add]
    simp only [decide_true, ite_true, Nat.cast_one]
    rw [one_div_mul_cancel (hpos b).ne']
  simp only [ha, decide_false, Bool.false_eq_true, ite_false]
  unfold eps
  split_ifs with hpt
  · rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp0 _), hq]
    push_cast
    rw [← pow_add]
    have : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by ring
    rw [this]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (hpos _)]
    have h1 := hq a
    have h2 := hq (b + 1)
    have h3 := hq (a + b)
    have h4 : ((p : ℚ) + 1) * psiC p = (p : ℚ) ^ 3 + 1 := by
      have := hq 1; simpa using this
    have key : ((p : ℚ) ^ (2 * a + 1) + 1) * ((p : ℚ) ^ (2 * (b + 1) + 1) + 1)
        ≤ ((p : ℚ) ^ 3 + 1) * ((p : ℚ) ^ (2 * (a + b) + 1) + 1) := by
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      have hA : (1 : ℚ) ≤ (p : ℚ) ^ (2 * c) := one_le_pow₀ hp1
      have hB : (1 : ℚ) ≤ (p : ℚ) ^ (2 * b) := one_le_pow₀ hp1
      have e1 : (p : ℚ) ^ (2 * (c + 1) + 1) = p ^ 3 * p ^ (2 * c) := by rw [← pow_add]; ring_nf
      have e2 : (p : ℚ) ^ (2 * (b + 1) + 1) = p ^ 3 * p ^ (2 * b) := by rw [← pow_add]; ring_nf
      have e3 : (p : ℚ) ^ (2 * (c + 1 + b) + 1) = p ^ 3 * p ^ (2 * c) * p ^ (2 * b) := by
        rw [← pow_add, ← pow_add]; ring_nf
      rw [e1, e2, e3]
      nlinarith [mul_nonneg (mul_nonneg (pow_pos hp0 3).le (sub_nonneg.2 hA)) (sub_nonneg.2 hB)]
    have hsq : (0 : ℚ) < ((p : ℚ) + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hsq
    calc ((p : ℚ) + 1) ^ 2 * ((psiC (p ^ a) : ℚ) * psiC (p ^ (b + 1)))
        = (((p : ℚ) + 1) * psiC (p ^ a)) * (((p : ℚ) + 1) * psiC (p ^ (b + 1))) := by ring
      _ ≤ (((p : ℚ) + 1) * psiC p) * (((p : ℚ) + 1) * psiC (p ^ (a + b))) := by
          rw [h1, h2, h3, h4]; exact key
      _ = ((p : ℚ) + 1) ^ 2 * ((psiC p : ℚ) * psiC (p ^ (a + b))) := by ring

lemma psiC_vals : psiC 2 = 3 ∧ psiC 3 = 7 ∧ psiC 5 = 21 ∧ psiC 4 = 11 ∧ psiC 9 = 61 ∧
    psiC 8 = 43 ∧ psiC 16 = 171 ∧ psiC 32 = 683 ∧ psiC 64 = 2731 ∧ psiC 25 = 521 := by
  have h : ∀ {p : ℕ}, p.Prime → ∀ k v, (p + 1) * v = p ^ (2 * k + 1) + 1 → psiC (p ^ k) = v :=
    fun {p} hp k v hv =>
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) ((psiC_prime_pow hp k).trans hv.symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h Nat.prime_two 1 3 (by norm_num)
  · exact h Nat.prime_three 1 7 (by norm_num)
  · exact h Nat.prime_five 1 21 (by norm_num)
  · exact h Nat.prime_two 2 11 (by norm_num)
  · exact h Nat.prime_three 2 61 (by norm_num)
  · exact h Nat.prime_two 3 43 (by norm_num)
  · exact h Nat.prime_two 4 171 (by norm_num)
  · exact h Nat.prime_two 5 683 (by norm_num)
  · exact h Nat.prime_two 6 2731 (by norm_num)
  · exact h Nat.prime_five 2 521 (by norm_num)

/-- The exponents of 2, 3 and 5 in the five group orders 24, 48, 48, 60, 96. -/
def ex (n : ℕ) : ℕ × ℕ × ℕ :=
  if n = 24 then (3, 1, 0) else if n = 48 then (4, 1, 0) else if n = 60 then (2, 1, 1)
  else (5, 1, 0)

/-- The weighted sum of one spectrum. -/
noncomputable def specSum (L : List (ℕ × ℕ)) (e : ℕ × ℕ × ℕ) (z2 z3 z5 : Bool) : ℚ :=
  (L.map fun x => (x.2 : ℚ) * ((x.1 : ℚ) * factorBound 2 e.1 z2 x.1 * factorBound 3 e.2.1 z3 x.1 *
    (if e.2.2 = 0 then 1 else factorBound 5 e.2.2 z5 x.1))).sum

lemma specSum_permFour (z2 z3 z5 : Bool) :
    301 * specSum spectrumPermFour (3, 1, 0) z2 z3 z5 ≤ 67 ∧
      (301 * specSum spectrumPermFour (3, 1, 0) z2 z3 z5 = 67 → z2 = true ∧ z3 = true) := by
  obtain ⟨h2, h3, h5, h4, h9, h8, h16, h32, h64, h25⟩ := psiC_vals
  cases z2 <;> cases z3 <;> norm_num [specSum, spectrumPermFour, factorBound, h2, h3, h9, h8, h16]

lemma specSum_lt_2 (z2 z3 z5 : Bool) :
    301 * specSum [(1,1),(2,19),(3,8),(4,12),(6,8)] (4, 1, 0) z2 z3 z5 < 67 := by
  obtain ⟨h2, h3, h5, h4, h9, h8, h16, h32, h64, h25⟩ := psiC_vals
  cases z2 <;> cases z3 <;> cases z5 <;>
    norm_num [specSum, factorBound, h2, h3, h5, h4, h9, h8, h16, h32, h64, h25]

lemma specSum_lt_3 (z2 z3 z5 : Bool) :
    301 * specSum [(1,1),(2,7),(3,8),(4,24),(6,8)] (4, 1, 0) z2 z3 z5 < 67 := by
  obtain ⟨h2, h3, h5, h4, h9, h8, h16, h32, h64, h25⟩ := psiC_vals
  cases z2 <;> cases z3 <;> cases z5 <;>
    norm_num [specSum, factorBound, h2, h3, h5, h4, h9, h8, h16, h32, h64, h25]

lemma specSum_lt_4 (z2 z3 z5 : Bool) :
    301 * specSum [(1,1),(2,15),(3,20),(5,24)] (2, 1, 1) z2 z3 z5 < 67 := by
  obtain ⟨h2, h3, h5, h4, h9, h8, h16, h32, h64, h25⟩ := psiC_vals
  cases z2 <;> cases z3 <;> cases z5 <;>
    norm_num [specSum, factorBound, h2, h3, h5, h4, h9, h8, h16, h32, h64, h25]

lemma specSum_lt_5 (z2 z3 z5 : Bool) :
    301 * specSum [(1,1),(2,15),(3,32),(4,24),(8,24)] (5, 1, 0) z2 z3 z5 < 67 := by
  obtain ⟨h2, h3, h5, h4, h9, h8, h16, h32, h64, h25⟩ := psiC_vals
  cases z2 <;> cases z3 <;> cases z5 <;>
    norm_num [specSum, factorBound, h2, h3, h5, h4, h9, h8, h16, h32, h64, h25]

lemma finite_check : ∀ L ∈ spectra, ∀ z2 z3 z5 : Bool,
    301 * specSum L (ex (Multiset.card (expand L))) z2 z3 z5 ≤ 67 ∧
      (301 * specSum L (ex (Multiset.card (expand L))) z2 z3 z5 = 67 →
        L = spectrumPermFour ∧ z2 = true ∧ z3 = true) := by
  intro L hL z2 z3 z5
  simp only [spectra, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl <;> rw [card_expand]
  · exact ⟨(specSum_permFour z2 z3 z5).1, fun h => ⟨rfl, (specSum_permFour z2 z3 z5).2 h⟩⟩
  · exact ⟨(specSum_lt_2 z2 z3 z5).le, fun h => absurd h (specSum_lt_2 z2 z3 z5).ne⟩
  · exact ⟨(specSum_lt_3 z2 z3 z5).le, fun h => absurd h (specSum_lt_3 z2 z3 z5).ne⟩
  · exact ⟨(specSum_lt_4 z2 z3 z5).le, fun h => absurd h (specSum_lt_4 z2 z3 z5).ne⟩
  · exact ⟨(specSum_lt_5 z2 z3 z5).le, fun h => absurd h (specSum_lt_5 z2 z3 z5).ne⟩

/-! ## The weighted sum over a quotient with one of the five spectra -/

lemma psiC_eq_prod (n : ℕ) (hn : n ≠ 0) (U : Finset ℕ) (hU : n.primeFactors ⊆ U) :
    psiC n = ∏ p ∈ U, psiC (p ^ n.factorization p) := by
  rw [psiC_eq_prod_primeFactors hn]
  refine Finset.prod_subset hU fun p _ hp => ?_
  have : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
  simp [this, psiC_one]

lemma fac235 (a b c p : ℕ) : (2 ^ a * 3 ^ b * 5 ^ c).factorization p
    = if p = 2 then a else if p = 3 then b else if p = 5 then c else 0 := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Nat.prime_five.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

lemma spectra_card : ∀ L ∈ spectra,
    Multiset.card (expand L) =
        2 ^ (ex (Multiset.card (expand L))).1 * 3 ^ (ex (Multiset.card (expand L))).2.1
          * 5 ^ (ex (Multiset.card (expand L))).2.2 := by
  intro L hL
  simp only [spectra, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl <;> rw [card_expand] <;> rfl

/-- the last step: a quotient with one of the five spectra bounds the weighted sum, with
equality only for the spectrum of `S₄` and `k` prime to 6 -/
lemma bound_of_spectrum (H : Type) [Group H] [Fintype H] (L : List (ℕ × ℕ)) (hL : L ∈ spectra)
    (hsp : (univ : Finset H).val.map orderOf = expand L) (k : ℕ) (hk : k ≠ 0) :
    301 * ∑ z : H, orderOf z * epsProd k (orderOf z) ≤ 67 * psiC (Fintype.card H * k) ∧
      (301 * ∑ z : H, orderOf z * epsProd k (orderOf z) = 67 * psiC (Fintype.card H * k) →
        L = spectrumPermFour ∧ ¬ 2 ∣ k ∧ ¬ 3 ∣ k) := by
  classical
  have hcard : Fintype.card H = Multiset.card (expand L) := by
    rw [← hsp, Multiset.card_map]; rfl
  have hfc := finite_check L hL (decide (k.factorization 2 = 0)) (decide (k.factorization 3 = 0))
    (decide (k.factorization 5 = 0))
  have h235 := spectra_card L hL
  rw [← hcard] at hfc h235
  set m := Fintype.card H with hm
  set e2 := (ex m).1
  set e3 := (ex m).2.1
  set e5 := (ex m).2.2
  have hm0 : m ≠ 0 := Fintype.card_ne_zero
  have hmf : ∀ p, m.factorization p
      = if p = 2 then e2 else if p = 3 then e3 else if p = 5 then e5 else 0 := by
    intro p; rw [h235]; exact fac235 _ _ _ _
  set T : Finset ℕ := {2, 3, 5} with hT
  set R := ∏ p ∈ k.primeFactors \ T, psiC (p ^ k.factorization p) with hR
  have hmem : ∀ p, p ∈ T ↔ p = 2 ∨ p = 3 ∨ p = 5 := fun p => by simp [hT]
  -- `psiC (m * k)`
  have hn : psiC (m * k) = (psiC (2 ^ (k.factorization 2 + e2))
      * psiC (3 ^ (k.factorization 3 + e3)) * psiC (5 ^ (k.factorization 5 + e5))) * R := by
    have hsub : (m * k).primeFactors ⊆ T ∪ (k.primeFactors \ T) := by
      intro p hp
      rw [Finset.union_sdiff_self_eq_union, Finset.mem_union]
      rw [Nat.primeFactors_mul hm0 hk, Finset.mem_union] at hp
      rcases hp with hp | hp
      · left
        by_contra h
        rw [hmem] at h
        push Not at h
        have h0 : m.factorization p = 0 := by
          rw [hmf, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2]
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
        exact hp h0
      · exact Or.inr hp
    rw [psiC_eq_prod _ (mul_ne_zero hm0 hk) _ hsub, Finset.prod_union Finset.disjoint_sdiff]
    have hfm : ∀ p, (m * k).factorization p = k.factorization p + m.factorization p := fun p => by
      rw [Nat.factorization_mul hm0 hk, Finsupp.add_apply, add_comm]
    congr 1
    · rw [hT, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, hfm, hfm, hfm, hmf, hmf, hmf, ← mul_assoc]
      norm_num
    · refine Finset.prod_congr rfl fun p hp => ?_
      have h := (Finset.mem_sdiff.1 hp).2
      rw [hmem] at h
      push Not at h
      rw [hfm, hmf, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2, add_zero]
  -- `epsProd k t` for `t` dividing `m`
  have hE : ∀ t, t ∣ m → epsProd k t = (eps 2 (k.factorization 2) t * eps 3 (k.factorization 3) t
      * eps 5 (k.factorization 5) t) * R := by
    intro t ht
    have h1 : epsProd k t = ∏ p ∈ T ∪ (k.primeFactors \ T), eps p (k.factorization p) t := by
      unfold epsProd
      refine Finset.prod_subset ?_ fun p _ hp => ?_
      · rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right
      · have : k.factorization p = 0 :=
          Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
        rw [this]; unfold eps; split_ifs <;> simp [psiC_one]
    rw [h1, Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · rw [hT, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, ← mul_assoc]
    · refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hp1
      rw [hmem] at hp2
      push Not at hp2
      unfold eps
      rw [ite_eq_right]
      intro h
      have h3 : p ∣ m := h.trans ht
      have h4 : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm0 h3
      rw [hmf, ite_eq_right hp2.1, ite_eq_right hp2.2.1, ite_eq_right hp2.2.2] at h4
      exact lt_irrefl _ h4
  set term : ℕ → ℚ := fun t => (t : ℚ) * factorBound 2 e2 (decide (k.factorization 2 = 0)) t
    * factorBound 3 e3 (decide (k.factorization 3 = 0)) t
    * (if e5 = 0 then 1 else factorBound 5 e5 (decide (k.factorization 5 = 0)) t) with hterm
  have hle : ∀ z : H, ((orderOf z * epsProd k (orderOf z) : ℕ) : ℚ)
      ≤ term (orderOf z) * psiC (m * k) := by
    intro z
    have ht : orderOf z ∣ m := orderOf_dvd_card
    have h2 := eps_le_factorBound Nat.prime_two (k.factorization 2) e2 (orderOf z)
    have h3 := eps_le_factorBound Nat.prime_three (k.factorization 3) e3 (orderOf z)
    have h5 : (eps 5 (k.factorization 5) (orderOf z) : ℚ)
        ≤ (if e5 = 0 then 1 else factorBound 5 e5 (decide (k.factorization 5 = 0)) (orderOf z))
          * psiC (5 ^ (k.factorization 5 + e5)) := by
      split_ifs with h0
      · have h5t : ¬ 5 ∣ orderOf z := fun h => by
          have h4 : 0 < m.factorization 5 :=
            Nat.prime_five.factorization_pos_of_dvd hm0 (h.trans ht)
          rw [hmf] at h4
          norm_num [h0] at h4
        rw [one_mul, h0, add_zero]
        unfold eps
        rw [ite_eq_right h5t]
      · exact eps_le_factorBound Nat.prime_five _ _ _
    have hprod := mul_le_mul (mul_le_mul h2 h3 (Nat.cast_nonneg _)
      (le_trans (Nat.cast_nonneg _) h2)) h5 (Nat.cast_nonneg _)
      (mul_nonneg (le_trans (Nat.cast_nonneg _) h2) (le_trans (Nat.cast_nonneg _) h3))
    have hnn : (0 : ℚ) ≤ (orderOf z : ℚ) * (R : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_left hprod hnn
    rw [hE _ ht, hn]
    push_cast
    rw [hterm]
    calc _ = ((orderOf z : ℚ) * R) * ((eps 2 (k.factorization 2) (orderOf z) : ℚ)
            * eps 3 (k.factorization 3) (orderOf z) * eps 5 (k.factorization 5) (orderOf z)) := by
          ring
      _ ≤ _ := this
      _ = _ := by ring
  have hsum : ∑ z : H, term (orderOf z) = specSum L (ex m) (decide (k.factorization 2 = 0))
      (decide (k.factorization 3 = 0)) (decide (k.factorization 5 = 0)) := by
    have h : ∑ z : H, term (orderOf z) = ((expand L).map term).sum := by
      rw [← hsp, Multiset.map_map]; rfl
    rw [h, sum_map_expand]; rfl
  have hpos : (0 : ℚ) < psiC (m * k) := by exact_mod_cast psiC_pos (mul_ne_zero hm0 hk)
  have htot : (301 : ℚ) * ((∑ z : H, orderOf z * epsProd k (orderOf z) : ℕ) : ℚ)
      ≤ (301 * specSum L (ex m) (decide (k.factorization 2 = 0))
      (decide (k.factorization 3 = 0)) (decide (k.factorization 5 = 0))) * psiC (m * k) := by
    rw [Nat.cast_sum]
    calc (301 : ℚ) * ∑ z : H, ((orderOf z * epsProd k (orderOf z) : ℕ) : ℚ)
        ≤ 301 * ∑ z : H, term (orderOf z) * psiC (m * k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hle z) (by norm_num)
      _ = _ := by rw [← Finset.sum_mul, hsum, mul_assoc]
  refine ⟨?_, fun heq => ?_⟩
  · exact_mod_cast htot.trans (mul_le_mul_of_nonneg_right hfc.1 hpos.le)
  · have heq' : (301 : ℚ) * ((∑ z : H, orderOf z * epsProd k (orderOf z) : ℕ) : ℚ)
        = 67 * psiC (m * k) := by exact_mod_cast heq
    rw [heq'] at htot
    obtain ⟨h1, h2, h3⟩ := hfc.2 (le_antisymm hfc.1 (le_of_mul_le_mul_right htot hpos))
    refine ⟨h1, fun h => ?_, fun h => ?_⟩
    · exact (Nat.prime_two.factorization_pos_of_dvd hk h).ne' (of_decide_eq_true h2)
    · exact (Nat.prime_three.factorization_pos_of_dvd hk h).ne' (of_decide_eq_true h3)

/-! ## Dividing out a Sylow subgroup or a core -/

/-- If `ψ′(G) ≥ 67/301` and `G` is not trivial, then `G` has a non-trivial normal cyclic
Sylow subgroup, or a cyclic subgroup of index at most 14. -/
theorem exists_sylow_or_index_le (G : Type*) [Group G] [Fintype G] (h1 : Fintype.card G ≠ 1)
    (hG : 67 * psiC (Fintype.card G) ≤ 301 * psi G) :
    (∃ (P a : ℕ) (K : Subgroup G), P.Prime ∧ a ≠ 0 ∧ K.Normal ∧ IsCyclic K ∧
      Nat.card K = P ^ a ∧ ¬ P ∣ K.index) ∨ ∃ C : Subgroup G, IsCyclic C ∧ C.index ≤ 14 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card G = n := ⟨_, rfl⟩
  rw [hn] at hG h1
  have hn0 : n ≠ 0 := hn ▸ Fintype.card_ne_zero
  -- an element of large order
  obtain ⟨x, hx⟩ : ∃ x : G, 67 * psiC n ≤ 301 * (n * orderOf x) := by
    by_contra h
    push Not at h
    have : ∑ x : G, 301 * (n * orderOf x) < ∑ _x : G, 67 * psiC n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => h x
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hn,
      smul_eq_mul] at this
    have h2 : n * (301 * psi G) < n * (67 * psiC n) := by
      unfold psi; linarith
    exact absurd (Nat.lt_of_mul_lt_mul_left h2) (not_lt.2 hG)
  set C := Subgroup.zpowers x with hCdef
  set i := C.index with hi
  have hxi : orderOf x * i = n := by
    rw [← hn, ← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index C, Nat.card_zpowers]
  have hi0 : i ≠ 0 := right_ne_zero_of_mul (hxi ▸ hn0)
  have hbound : 67 * i * ∏ p ∈ n.primeFactors, p < 301 * ∏ p ∈ n.primeFactors, (p + 1) := by
    set A := ∏ p ∈ n.primeFactors, p
    set B := ∏ p ∈ n.primeFactors, (p + 1)
    have hB : 0 < B := Finset.prod_pos fun p _ => Nat.succ_pos p
    have h2 := sq_mul_prod_lt (n := n) (by omega)
    have h3 : n ^ 2 * (67 * i * A) < n ^ 2 * (301 * B) := by
      calc n ^ 2 * (67 * i * A) = 67 * i * (n ^ 2 * A) := by ring
        _ < 67 * i * (psiC n * B) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (67 * psiC n) * (i * B) := by ring
        _ ≤ (301 * (n * orderOf x)) * (i * B) := Nat.mul_le_mul_right _ hx
        _ = n ^ 2 * (301 * B) := by rw [← hxi]; ring
    exact Nat.lt_of_mul_lt_mul_left h3
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  set P := n.primeFactors.max' hne with hPdef
  have hPmem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hP : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  have : Fact P.Prime := ⟨hP⟩
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hPmem
  by_cases hiP : i < P
  · left
    -- the Sylow `P`-subgroup is a normal subgroup of `⟨x⟩`
    set a := n.factorization P with ha
    have ha0 : a ≠ 0 := (hP.factorization_pos_of_dvd hn0 hPn).ne'
    have hox : orderOf x ≠ 0 := (orderOf_pos x).ne'
    have hPa : P ^ a ∣ orderOf x := by
      have h0 : i.factorization P = 0 :=
        Nat.factorization_eq_zero_of_lt hiP
      have : (orderOf x).factorization P = a := by
        rw [ha, ← hxi, Nat.factorization_mul hox hi0, Finsupp.add_apply, h0, add_zero]
      exact this ▸ Nat.ordProj_dvd _ _
    set y := x ^ (orderOf x / P ^ a) with hy
    have hoy : orderOf y = P ^ a := by
      have h0 : orderOf x / P ^ a ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) hPa) (pow_pos hP.pos a)).ne'
      rw [hy, orderOf_pow_of_dvd h0 (Nat.div_dvd_of_dvd hPa), Nat.div_div_self hPa hox]
    set K := Subgroup.zpowers y with hKdef
    have hKcard : Nat.card K = P ^ a := by rw [Nat.card_zpowers, hoy]
    have hKsyl : Nat.card K = P ^ (Nat.card G).factorization P := by
      rw [hKcard, Nat.card_eq_fintype_card, hn]
    set S : Sylow P G := Sylow.ofCard K hKsyl with hSdef
    have hSK : (S : Subgroup G) = K := Sylow.coe_ofCard _ _
    have hCN : C ≤ Subgroup.normalizer (K : Set G) := by
      rw [hCdef, Subgroup.zpowers_le]
      have hcomm : Commute x y := (Commute.refl x).pow_right _
      refine Subgroup.mem_normalizer_iff.2 fun h => ?_
      constructor
      · intro hh
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hh
        have : x * h * x⁻¹ = h := by
          rw [← hj, (hcomm.zpow_right j).eq, mul_inv_cancel_right]
        rwa [this]
      · intro hh
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hh
        have h2 : x * h = y ^ j * x := by rw [hj, inv_mul_cancel_right]
        rw [← (hcomm.zpow_right j).eq] at h2
        rw [mul_left_cancel h2]
        exact hh |> fun _ => Subgroup.zpow_mem _ (Subgroup.mem_zpowers y) j
    have hone : Nat.card (Sylow P G) = 1 := by
      have h2 : Nat.card (Sylow P G) ∣ i := by
        have hset : (S : Set G) = (K : Set G) := by rw [← hSK]; rfl
        rw [Sylow.card_eq_index_normalizer S, hset]
        exact Subgroup.index_dvd_of_le hCN
      have h3 : Nat.card (Sylow P G) < P :=
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h2) hiP
      have h4 := card_sylow_modEq_one P G
      unfold Nat.ModEq at h4
      rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt hP.one_lt] at h4
    have : Subsingleton (Sylow P G) := (Nat.card_eq_one_iff_unique.1 hone).1
    have : K.Normal := hSK ▸ Sylow.normal_of_subsingleton S
    refine ⟨P, a, K, hP, ha0, inferInstance, inferInstance, hKcard, ?_⟩
    have h := Subgroup.card_mul_index K
    rw [hKcard, Nat.card_eq_fintype_card, hn] at h
    have h2 : K.index = n / P ^ a :=
      (Nat.div_eq_of_eq_mul_right (pow_pos hP.pos a) h.symm).symm
    rw [h2]
    exact Nat.not_dvd_ordCompl hP hn0
  · -- the index is at most 14
    right
    refine ⟨C, inferInstance, ?_⟩
    have hiP' : P ≤ i := not_lt.1 hiP
    by_contra h
    have h15 : 15 ≤ i := by omega
    have hsub : n.primeFactors ⊆ Nat.primesBelow (i + 1) := by
      intro p hp
      refine Nat.mem_primesBelow.2 ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
      have := Finset.le_max' _ p hp
      omega
    have h2 := prime_prod_bound i h15
    rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub] at h2
    set D := Nat.primesBelow (i + 1) \ n.primeFactors
    set A := ∏ p ∈ n.primeFactors, p
    set B := ∏ p ∈ n.primeFactors, (p + 1)
    have hD : ∏ q ∈ D, q ≤ ∏ q ∈ D, (q + 1) := Finset.prod_le_prod fun q _ => Nat.le_succ q
    have hD0 : 0 < ∏ q ∈ D, q := Finset.prod_pos fun q hq =>
      (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.1 hq).1).pos
    have h3 : 67 * i * ((∏ q ∈ D, q) * A) < 301 * ((∏ q ∈ D, (q + 1)) * B) := by
      calc 67 * i * ((∏ q ∈ D, q) * A) = (67 * i * A) * ∏ q ∈ D, q := by ring
        _ < (301 * B) * ∏ q ∈ D, q := Nat.mul_lt_mul_of_pos_right hbound hD0
        _ ≤ (301 * B) * ∏ q ∈ D, (q + 1) := Nat.mul_le_mul_left _ hD
        _ = 301 * ((∏ q ∈ D, (q + 1)) * B) := by ring
    exact absurd h2 (not_le.2 h3)

/-- Dividing out a normal cyclic Sylow subgroup does not lower `ψ′`. -/
theorem psi_le_quotient_mul {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [K.Normal]
    [IsCyclic K] [Fintype (G ⧸ K)] {P a : ℕ} (hP : P.Prime) (ha0 : a ≠ 0)
    (hKcard : Nat.card K = P ^ a) (hidx : ¬ P ∣ K.index) :
    psi G ≤ psi (G ⧸ K) * psiC (P ^ a) := by
  have hQ : Fintype.card (G ⧸ K) = K.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hEeq : ∀ z : G ⧸ K, epsProd (P ^ a) (orderOf z) = psiC (P ^ a) := by
    intro z
    unfold epsProd
    rw [Nat.primeFactors_prime_pow ha0 hP, Finset.prod_singleton, hP.factorization_pow,
      Finsupp.single_eq_same]
    unfold eps
    rw [ite_eq_right]
    intro h
    exact hidx (hQ ▸ h.trans orderOf_dvd_card)
  refine (psi_le K).trans (le_of_eq ?_)
  unfold psi
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by rw [hKcard, hEeq]

lemma psiC_card_eq {G : Type*} [Group G] [Fintype G] (K : Subgroup G) {P a : ℕ} (hP : P.Prime)
    (hKcard : Nat.card K = P ^ a) (hidx : ¬ P ∣ K.index) :
    psiC (Fintype.card G) = psiC (P ^ a) * psiC K.index := by
  rw [← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index K, hKcard,
    psiC_mul_coprime (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 hidx))]

/-- A group that is not metanilpotent and has a cyclic subgroup `C` of index at most 14 has
one of the five spectra modulo the core of `C`. -/
theorem exists_spectrum_quotient_core (hC : Classification) (G : Type) [Group G] [Fintype G]
    (C : Subgroup G) [IsCyclic C] (hi14 : C.index ≤ 14) (hG : ¬ Metanilpotent G)
    [Fintype (G ⧸ C.normalCore)] :
    ∃ L ∈ spectra, (univ : Finset (G ⧸ C.normalCore)).val.map orderOf = expand L := by
  set K := C.normalCore with hKdef
  have : IsCyclic K := Subgroup.isCyclic_of_le (Subgroup.normalCore_le C)
  have hH : ¬ Metanilpotent (G ⧸ K) := fun h => hG (metanilpotent_of_quotient_cyclic K h)
  set f := QuotientGroup.mk' K with hf
  have hfs : Function.Surjective f := QuotientGroup.mk'_surjective K
  have hker : f.ker ≤ C := by
    rw [hf, QuotientGroup.ker_mk']; exact Subgroup.normalCore_le C
  set C' := C.map f with hC'
  have hC'c : IsCyclic C' :=
    isCyclic_of_surjective (f.subgroupMap C) (f.subgroupMap_surjective C)
  have hcore : C'.normalCore = ⊥ := by
    set N := C'.normalCore.comap f with hNdef
    have hNC : N ≤ C := by
      have : N ≤ C'.comap f := Subgroup.comap_mono (Subgroup.normalCore_le C')
      rwa [hC', Subgroup.comap_map_eq_self hker] at this
    have hNK : N ≤ K := Subgroup.normal_le_normalCore.2 hNC
    have h2 : C'.normalCore = N.map f := (Subgroup.map_comap_eq_self_of_surjective hfs _).symm
    rw [h2, eq_bot_iff]
    refine (Subgroup.map_mono hNK).trans (le_of_eq ?_)
    rw [Subgroup.map_eq_bot_iff, hf, QuotientGroup.ker_mk']
  have hidx : C'.index ≤ 14 := by
    rw [hC', Subgroup.index_map_eq C hfs hker]; exact hi14
  convert hC (G ⧸ K) C' hC'c hcore hidx hH

lemma card_quotient_mul {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [Fintype (G ⧸ K)] :
    Fintype.card (G ⧸ K) * Nat.card K = Fintype.card G := by
  rw [← Nat.card_eq_fintype_card, ← Subgroup.card_eq_card_quotient_mul_card_subgroup K,
    Nat.card_eq_fintype_card]

end Fitting

open Fitting in
/-- **Conditional on `Classification`.** If `ψ′(G) > 67/301`, that is
`67 ψ(C_|G|) < 301 ψ(G)`, then `G` has a nilpotent normal subgroup with nilpotent
quotient. -/
theorem metanilpotent_of_psi (hC : Classification) (G : Type) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) < 301 * psi G) : Metanilpotent G := by
  induction hn : Fintype.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  classical
  by_cases h1 : Fintype.card G = 1
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.1 h1.le
    exact ⟨⊥, inferInstance, inferInstance, inferInstance⟩
  rcases exists_sylow_or_index_le G h1 hG.le with
    ⟨P, a, K, hP, ha0, _, _, hKcard, hidx⟩ | ⟨C, _, hi14⟩
  · have hle := psi_le_quotient_mul K hP ha0 hKcard hidx
    have hmul := psiC_card_eq K hP hKcard hidx
    have hQ : Fintype.card (G ⧸ K) = K.index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    have hQG : 67 * psiC (Fintype.card (G ⧸ K)) < 301 * psi (G ⧸ K) := by
      rw [hQ]
      have h2 : psiC (P ^ a) * (67 * psiC K.index) < psiC (P ^ a) * (301 * psi (G ⧸ K)) := by
        calc psiC (P ^ a) * (67 * psiC K.index) = 67 * psiC (Fintype.card G) := by rw [hmul]; ring
          _ < 301 * psi G := hG
          _ ≤ 301 * (psi (G ⧸ K) * psiC (P ^ a)) := Nat.mul_le_mul_left _ hle
          _ = psiC (P ^ a) * (301 * psi (G ⧸ K)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2
    have hmn : Fintype.card (G ⧸ K) < n := by
      rw [← hn, ← card_quotient_mul K, hKcard]
      exact lt_mul_of_one_lt_right Fintype.card_pos (Nat.one_lt_pow ha0 hP.one_lt)
    exact metanilpotent_of_quotient_cyclic K (ih _ hmn (G ⧸ K) hQG rfl)
  · by_contra hnot
    obtain ⟨L, hL, hsp⟩ := exists_spectrum_quotient_core hC G C hi14 hnot
    have : IsCyclic C.normalCore := Subgroup.isCyclic_of_le (Subgroup.normalCore_le C)
    have h2 := (bound_of_spectrum _ L hL hsp (Nat.card C.normalCore) Nat.card_pos.ne').1
    rw [card_quotient_mul] at h2
    exact absurd hG (not_lt.2 ((Nat.mul_le_mul_left _ (psi_le C.normalCore)).trans h2))

end PsiQ2
