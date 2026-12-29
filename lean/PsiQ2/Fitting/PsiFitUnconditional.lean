import PsiQ2.Fitting.PsiFitEquality
import PsiQ2.Fitting.SolvableQuotient
import PsiQ2.General.CyclicMaximality

/-!
# `ψ′(G) ≥ 67/301` and Fitting length, without the list of five spectra (GT Brief 20)

`metanilpotent_of_lt_psi`: if `ψ′(G) > 67/301`, then `G` is metanilpotent.
`mulEquiv_perm_four_prod_of_le_psi`: if `ψ′(G) ≥ 67/301` and `G` is not metanilpotent, then
`G` is `S₄ × C_m` with `m` prime to 6. Both are unconditional: the named hypothesis
`Classification` of `metanilpotent_of_psi` and `mulEquiv_perm_four_prod_of_psi` is not used.
It is not proved here either; Propositions A and B take its place.
-/

namespace PsiQ2

open Finset

namespace Fitting

/-- A prime `p` dividing `|G|` but not the index `i` of a cyclic subgroup gives a normal cyclic
Sylow subgroup, if no divisor of `i` other than 1 is `1` modulo `p`. -/
lemma exists_sylow_of_removable {G : Type*} [Group G] [Finite G] (C : Subgroup G) [IsCyclic C]
    {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G) (hpi : ¬ p ∣ C.index)
    (hd : ∀ d, d ∣ C.index → d ≡ 1 [MOD p] → d = 1) :
    ∃ (a : ℕ) (K : Subgroup G), a ≠ 0 ∧ K.Normal ∧ IsCyclic K ∧ Nat.card K = p ^ a ∧
      ¬ p ∣ K.index := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p C) := inferInstance
  let K : Subgroup G := (P₀ : Subgroup C).map C.subtype
  have hKC : K ≤ C := Subgroup.map_subtype_le _
  have hKp : IsPGroup p K := P₀.isPGroup.map _
  have hKi : ¬ p ∣ K.index := by
    change ¬ p ∣ ((P₀ : Subgroup C).map C.subtype).index
    rw [Subgroup.index_map_subtype]
    exact fun h => (hp.dvd_mul.1 h).elim P₀.not_dvd_index hpi
  let S : Sylow p G := hKp.toSylow hKi
  have hCN : C ≤ Subgroup.normalizer (K : Set G) := le_normalizer_of_conj_mem fun g hg w hw => by
    have : g * w = w * g :=
      congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨g, hg⟩ : C) ⟨w, hKC hw⟩)
    rwa [this, mul_inv_cancel_right]
  have hone : Nat.card (Sylow p G) = 1 := by
    refine hd _ ?_ (card_sylow_modEq_one p G)
    rw [Sylow.card_eq_index_normalizer S]
    exact Subgroup.index_dvd_of_le hCN
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 hone).1
  have hKn : K.Normal := Sylow.normal_of_subsingleton S
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hKp
  refine ⟨a, K, ?_, hKn, Subgroup.isCyclic_of_le hKC, ha, hKi⟩
  rintro rfl
  have h := K.card_mul_index
  rw [ha, pow_zero, one_mul] at h
  exact hKi (h ▸ hpG)

/-- The bound (1) of the paper proof may be checked on a larger set of primes. -/
lemma bound_of_subset {T U : Finset ℕ} (h : T ⊆ U) (hU : ∀ q ∈ U, 0 < q) {i : ℕ}
    (hb : 67 * i * ∏ p ∈ T, p < 301 * ∏ p ∈ T, (p + 1)) :
    67 * i * ∏ p ∈ U, p < 301 * ∏ p ∈ U, (p + 1) := by
  rw [← Finset.prod_sdiff h, ← Finset.prod_sdiff h]
  have hD : ∏ q ∈ U \ T, q ≤ ∏ q ∈ U \ T, (q + 1) := Finset.prod_le_prod fun q _ => Nat.le_succ q
  have hD0 : 0 < ∏ q ∈ U \ T, q := Finset.prod_pos fun q hq => hU q (Finset.mem_sdiff.1 hq).1
  calc 67 * i * ((∏ q ∈ U \ T, q) * ∏ p ∈ T, p) = (67 * i * ∏ p ∈ T, p) * ∏ q ∈ U \ T, q := by
        ring
    _ < (301 * ∏ p ∈ T, (p + 1)) * ∏ q ∈ U \ T, q := Nat.mul_lt_mul_of_pos_right hb hD0
    _ ≤ (301 * ∏ p ∈ T, (p + 1)) * ∏ q ∈ U \ T, (q + 1) := Nat.mul_le_mul_left _ hD
    _ = 301 * ((∏ q ∈ U \ T, (q + 1)) * ∏ p ∈ T, (p + 1)) := by ring

/-- the primes that may survive for the indices 12, 13 and 14 -/
def survivors (i : ℕ) : Finset ℕ :=
  if i = 12 then {2, 3, 5, 11} else if i = 13 then {2, 3, 13} else {2, 3, 7, 13}

lemma mem_survivors : ∀ i ∈ Finset.Icc 12 14, ∀ p ∈ Finset.range 15, p.Prime →
    (p ∣ i ∨ ∃ d ∈ i.divisors, d % p = 1 % p ∧ d ≠ 1) → p ∈ survivors i := by
  decide +kernel

lemma survivors_bound : ∀ i ∈ Finset.Icc 12 14, (∀ q ∈ survivors i, 0 < q) ∧
    301 * ∏ p ∈ survivors i, (p + 1) ≤ 67 * i * ∏ p ∈ survivors i, p := by
  decide +kernel

/-- If `ψ′(G) ≥ 67/301` and `G` is not trivial, then `G` has a non-trivial normal cyclic
Sylow subgroup, or a cyclic subgroup of index at most 11. -/
theorem exists_sylow_or_index_le_eleven (G : Type*) [Group G] [Fintype G]
    (h1 : Fintype.card G ≠ 1) (hG : 67 * psiC (Fintype.card G) ≤ 301 * psi G) :
    (∃ (P a : ℕ) (K : Subgroup G), P.Prime ∧ a ≠ 0 ∧ K.Normal ∧ IsCyclic K ∧
      Nat.card K = P ^ a ∧ ¬ P ∣ K.index) ∨ ∃ C : Subgroup G, IsCyclic C ∧ C.index ≤ 11 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card G = n := ⟨_, rfl⟩
  rw [hn] at hG h1
  have hn0 : n ≠ 0 := hn ▸ Fintype.card_ne_zero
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
  obtain ⟨i, hi⟩ : ∃ i, C.index = i := ⟨_, rfl⟩
  have hxi : orderOf x * i = n := by
    rw [← hn, ← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index C, Nat.card_zpowers, hi]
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
  by_cases hrem : ∃ p ∈ n.primeFactors, ¬ p ∣ i ∧ ∀ d, d ∣ i → d ≡ 1 [MOD p] → d = 1
  · obtain ⟨p, hpn, hpi, hd⟩ := hrem
    have hp := Nat.prime_of_mem_primeFactors hpn
    have hpG : p ∣ Nat.card G := by
      rw [Nat.card_eq_fintype_card, hn]; exact Nat.dvd_of_mem_primeFactors hpn
    obtain ⟨a, K, h⟩ := exists_sylow_of_removable C hp hpG (hi ▸ hpi) (hi ▸ hd)
    exact Or.inl ⟨p, a, K, hp, h⟩
  refine Or.inr ⟨C, inferInstance, ?_⟩
  rw [hi]
  have hsurv : ∀ p ∈ n.primeFactors, p ∣ i ∨ ∃ d ∈ i.divisors, d % p = 1 % p ∧ d ≠ 1 := by
    intro p hp
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    refine hrem ⟨p, hp, h1, fun d hd hd1 => ?_⟩
    by_contra h3
    exact h2 ⟨d, Nat.mem_divisors.2 ⟨hd, hi0⟩, hd1, h3⟩
  have hle : ∀ p ∈ n.primeFactors, p ≤ i := by
    intro p hp
    rcases hsurv p hp with h | ⟨d, hd, hd1, hd2⟩
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h
    · by_contra hlt
      have hdi := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (Nat.dvd_of_mem_divisors hd)
      have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp1] at hd1
      exact hd2 hd1
  by_contra h
  by_cases h15 : 15 ≤ i
  · refine absurd (prime_prod_bound i h15) (not_le.2 (bound_of_subset (fun p hp => ?_)
      (fun q hq => (Nat.prime_of_mem_primesBelow hq).pos) hbound))
    exact Nat.mem_primesBelow.2
      ⟨Nat.lt_succ_of_le (hle p hp), Nat.prime_of_mem_primeFactors hp⟩
  · have hiI : i ∈ Finset.Icc 12 14 := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨hs1, hs2⟩ := survivors_bound i hiI
    refine absurd hs2 (not_le.2 (bound_of_subset (fun p hp => ?_) hs1 hbound))
    exact mem_survivors i hiI p (Finset.mem_range.2 (by have := hle p hp; omega))
      (Nat.prime_of_mem_primeFactors hp) (hsurv p hp)

/-- `ψ′ = 67/301` for the groups `S₄ × C_m`. -/
lemma IsPermFourProd.psi_card {G : Type*} [Group G] [Fintype G] (h : IsPermFourProd G) :
    301 * psi G = 67 * psiC (Fintype.card G) := by
  classical
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  have : NeZero m := ⟨by rintro rfl; norm_num at hm⟩
  have hc : Fintype.card G = 24 * m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    congr 1
    simp [ZMod.card]
  rw [hc, psi_mulEquiv e, psi_perm_four_prod m hm]

/-- The induction step for the unconditional theorem. -/
theorem isPermFourProd_of_quotient (G : Type*) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) ≤ 301 * psi G)
    {P a : ℕ} (K : Subgroup G) [K.Normal] [IsCyclic K] (hP : P.Prime) (ha0 : a ≠ 0)
    (hKcard : Nat.card K = P ^ a) (hidx : ¬ P ∣ K.index)
    (hQ' : IsPermFourProd (G ⧸ K)) : IsPermFourProd G := by
  classical
  have hle := psi_le_quotient_mul K hP ha0 hKcard hidx
  have hmul := psiC_card_eq K hP hKcard hidx
  have hQ : Fintype.card (G ⧸ K) = K.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hQeq : 301 * psi (G ⧸ K) = 67 * psiC K.index := by rw [hQ'.psi_card, hQ]
  obtain ⟨m, hm6, ⟨e⟩⟩ := hQ'
  -- a complement
  have hcopidx : (Nat.card K).Coprime K.index := by
    rw [hKcard]; exact Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 hidx)
  obtain ⟨F, hF⟩ := Subgroup.exists_right_complement'_of_coprime hcopidx
  let eF : G ⧸ K ≃* F := hF.symm.QuotientMulEquiv
  have hFcard : Nat.card F = K.index := by
    rw [← Nat.card_congr eF.toEquiv, Subgroup.index_eq_card]
  have hψF : psi F = psi (G ⧸ K) := (psi_mulEquiv eF).symm
  have hψK : psi K = psiC (P ^ a) := by
    rw [psi_of_cyclic, ← Nat.card_eq_fintype_card, hKcard]
  have hψ : psi G = psi K * psi F := by
    rw [hψK, hψF]
    refine le_antisymm (by rw [mul_comm]; exact hle) ?_
    have h : 301 * (psiC (P ^ a) * psi (G ⧸ K)) ≤ 301 * psi G := by
      calc 301 * (psiC (P ^ a) * psi (G ⧸ K)) = psiC (P ^ a) * (301 * psi (G ⧸ K)) := by ring
        _ = 67 * psiC (Fintype.card G) := by rw [hQeq, hmul]; ring
        _ ≤ _ := hG
    omega
  have hcent := (psi_le_mul_complement_and_eq_iff_centralizer hP (Nat.pos_of_ne_zero ha0) hKcard
    hF (by rw [hFcard]; exact hcopidx)).2.1 hψ
  obtain ⟨e1⟩ := nonempty_mulEquiv_prod_of_centralizer hF hcent
  -- `P` divides neither 6 nor `m`
  have hidx24 : K.index = 24 * m := by
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_perm]
    have h : Nat.card (Multiplicative (ZMod m)) = m := Nat.card_zmod m
    rw [h, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hP6 : (P ^ a).Coprime 6 := by
    refine Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 fun h => hidx ?_)
    rw [hidx24]; exact (h.trans (by norm_num : 6 ∣ 24)).mul_right m
  have hPm : m.Coprime (P ^ a) := by
    refine (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 fun h => hidx ?_)).symm
    rw [hidx24]; exact h.mul_left 24
  obtain ⟨e2⟩ := nonempty_mulEquiv_zmod_prod hKcard hPm
  refine ⟨m * P ^ a, Nat.Coprime.mul_left hm6 hP6, ⟨?_⟩⟩
  exact e1.trans (((MulEquiv.prodCongr (eF.symm.trans e) (MulEquiv.refl K)).trans
    MulEquiv.prodAssoc).trans (MulEquiv.prodCongr (MulEquiv.refl _) e2))

/-- The spectrum of `S₄`. -/
lemma spectrum_perm_four :
    (univ : Finset (Equiv.Perm (Fin 4))).val.map orderOf = expand spectrumPermFour := by
  simp_rw [orderOf_perm_four]
  decide +kernel

/-- If a group with the spectrum of `S₄` is a quotient of the solvable group `G`, then
`ψ′(G) ≤ 67/301`, and equality forces the kernel to be cyclic of order prime to 6. -/
lemma bound_of_surjective {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (hsol : Group.IsSolvable G) (hsp : (univ : Finset H).val.map orderOf = expand spectrumPermFour)
    (f : G →* H) (hf : Function.Surjective f)
    (hG : 67 * psiC (Fintype.card G) ≤ 301 * psi G) :
    IsCyclic f.ker ∧ ¬ 2 ∣ Nat.card f.ker ∧ ¬ 3 ∣ Nat.card f.ker := by
  classical
  set k := Nat.card f.ker with hk
  have hk0 : k ≠ 0 := Nat.card_pos.ne'
  have hfib : ∀ z : H, ∑ g with f g = z, orderOf g ≤ orderOf z * epsProd k (orderOf z) :=
    sum_fiber_le_of_ker k _ f inferInstance rfl
  have hsum : ∑ z : H, ∑ g with f g = z, orderOf g = psi G :=
    Finset.sum_fiberwise univ f fun g => orderOf g
  have hle : psi G ≤ ∑ z : H, orderOf z * epsProd k (orderOf z) :=
    hsum ▸ Finset.sum_le_sum fun z _ => hfib z
  have hcard : Fintype.card H * k = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk,
      ← f.ker.index_mul_card, Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top]
  have hb := bound_of_spectrum _ spectrumPermFour (by simp [spectra]) hsp k hk0
  rw [hcard] at hb
  have h1 : 301 * psi G ≤ 301 * ∑ z : H, orderOf z * epsProd k (orderOf z) :=
    Nat.mul_le_mul_left _ hle
  have heq : 301 * ∑ z : H, orderOf z * epsProd k (orderOf z) = 67 * psiC (Fintype.card G) :=
    le_antisymm hb.1 (hG.trans h1)
  obtain ⟨-, h2, h3⟩ := hb.2 heq
  refine ⟨?_, h2, h3⟩
  -- equality holds on the coset `ker f` itself
  have hψ : psi G = ∑ z : H, orderOf z * epsProd k (orderOf z) := by omega
  have hall := (Finset.sum_eq_sum_iff_of_le fun z _ => hfib z).1 (hsum.trans hψ) 1
    (Finset.mem_univ _)
  have hker : psi f.ker = ∑ g with f g = 1, orderOf g := by
    unfold psi
    rw [Finset.sum_subtype (univ.filter fun g => f g = 1) (p := fun g => g ∈ f.ker)
      (fun g => by simp [MonoidHom.mem_ker])]
    exact Finset.sum_congr rfl fun g _ => (Subgroup.orderOf_coe g).symm
  have hE : epsProd k 1 = psiC k := by
    rw [psiC_eq_prod k hk0 k.primeFactors subset_rfl]
    unfold epsProd eps
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ite_eq_right (fun h => (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.dvd_one.1 h))]
  refine isCyclic_of_psiC_le_psi ?_
  rw [hker, hall, orderOf_one, one_mul, hE, hk, Nat.card_eq_fintype_card]

end Fitting

open Fitting in
/-- If `ψ′(G) ≥ 67/301` and `G` is not metanilpotent, then `G` is `S₄ × C_m` for some `m` prime
to 6. Unconditional. -/
theorem mulEquiv_perm_four_prod_of_le_psi (G : Type) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) ≤ 301 * psi G) (hn : ¬ Metanilpotent G) :
    ∃ m : ℕ, m.Coprime 6 ∧ Nonempty (G ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod m)) := by
  change IsPermFourProd G
  induction hc : Fintype.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  classical
  -- the step for a normal cyclic Sylow subgroup
  have step : ∀ {P a : ℕ} (K : Subgroup G) (_ : K.Normal) (_ : IsCyclic K), P.Prime → a ≠ 0 →
      Nat.card K = P ^ a → ¬ P ∣ K.index → IsPermFourProd G := by
    intro P a K _ _ hP ha0 hKcard hidx
    refine isPermFourProd_of_quotient G hG K hP ha0 hKcard hidx (ih _ ?_ (G ⧸ K) ?_
      (fun h => hn (metanilpotent_of_quotient_cyclic K h)) rfl)
    · rw [← hc, ← card_quotient_mul K, hKcard]
      exact lt_mul_of_one_lt_right Fintype.card_pos (Nat.one_lt_pow ha0 hP.one_lt)
    · have hQ : Fintype.card (G ⧸ K) = K.index := by
        rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
      rw [hQ]
      refine Nat.le_of_mul_le_mul_left ?_ (psiC_pos (pow_pos hP.pos a).ne')
      calc psiC (P ^ a) * (67 * psiC K.index) = 67 * psiC (Fintype.card G) := by
            rw [psiC_card_eq K hP hKcard hidx]; ring
        _ ≤ 301 * psi G := hG
        _ ≤ 301 * (psi (G ⧸ K) * psiC (P ^ a)) :=
            Nat.mul_le_mul_left _ (psi_le_quotient_mul K hP ha0 hKcard hidx)
        _ = psiC (P ^ a) * (301 * psi (G ⧸ K)) := by ring
  have h1 : Fintype.card G ≠ 1 := fun h1 => by
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.1 h1.le
    exact hn ⟨⊥, inferInstance, inferInstance, inferInstance⟩
  rcases exists_sylow_or_index_le_eleven G h1 hG with
    ⟨P, a, K, hP, ha0, hKn, hKc, hKcard, hidx⟩ | ⟨C, _, hi⟩
  · exact step K hKn hKc hP ha0 hKcard hidx
  have hsol := isSolvable_of_cyclic_index_le_eleven G C hi
  obtain ⟨f, hf⟩ := exists_surjective_perm_four G C (by omega) hn
  obtain ⟨hcy, h2, h3⟩ := bound_of_surjective hsol spectrum_perm_four f hf hG
  by_cases hk1 : Nat.card f.ker = 1
  · have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).1 (Subgroup.card_eq_one.1 hk1)
    exact ⟨1, by norm_num,
      ⟨(MulEquiv.ofBijective f ⟨hinj, hf⟩).trans MulEquiv.prodUnique.symm⟩⟩
  · obtain ⟨P, hP, hPK⟩ := Nat.exists_prime_and_dvd hk1
    have hidx : ¬ P ∣ f.ker.index := by
      have h24 : f.ker.index = 2 ^ 3 * 3 := by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top,
          Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
      rw [h24]
      intro h
      rcases hP.dvd_mul.1 h with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 (hP.dvd_of_dvd_pow h) ▸ hPK)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_three).1 h ▸ hPK)
    obtain ⟨a, S, ha0, hSn, hSc, hScard, hSidx⟩ := exists_sylow_of_cyclic_normal f.ker hP hPK hidx
    exact step S hSn hSc hP ha0 hScard hSidx

/-- If `ψ′(G) > 67/301`, that is `67 ψ(C_|G|) < 301 ψ(G)`, then `G` has a nilpotent normal
subgroup with nilpotent quotient. Unconditional. -/
theorem metanilpotent_of_lt_psi (G : Type) [Group G] [Fintype G]
    (hG : 67 * psiC (Fintype.card G) < 301 * psi G) : Metanilpotent G := by
  by_contra hn
  have h : Fitting.IsPermFourProd G := mulEquiv_perm_four_prod_of_le_psi G hG.le hn
  exact hG.ne' h.psi_card

end PsiQ2
