import PsiQ2.General.CyclicPrimeDrop
import PsiQ2.GeneralQ.ThresholdLargeRank

/-!
# The supersolvability threshold: the inequality (GT Brief 17, M6)

If `G` is solvable of odd order with smallest prime divisor `q` and is not
supersolvable, then `ψ′(G) ≤ c`, where `c` is the largest value of
`thresholdVal` over the competing pairs at `q`.  Large chief factors are in
`GeneralQ/ThresholdLargeRank.lean`; this file treats rank `k < q`.
Unconditional.
-/

namespace PsiQ2

universe u v

open scoped Classical in
/-- If every element outside a subgroup `C` has order dividing `r`, and every
element has order dividing `r'`, with `r ∣ r'`, then `ψ(G)` is the sum of the
truncated orders over `G` and of the increments over `C`. -/
lemma psi_eq_sum_gcd_add (G : Type u) [Group G] [Fintype G] (C : Subgroup G) {r r' : ℕ}
    (hall : ∀ g : G, orderOf g ∣ r') (hout : ∀ g, g ∉ C → orderOf g ∣ r) :
    (psi G : ℚ) = ∑ g : G, ((orderOf g).gcd r : ℚ) +
      ∑ g : C, (((orderOf g).gcd r' : ℚ) - (orderOf g).gcd r) := by
  have h1 : ∑ g : C, (((orderOf g).gcd r' : ℚ) - (orderOf g).gcd r) =
      ∑ g : G, if g ∈ C then ((orderOf g).gcd r' : ℚ) - (orderOf g).gcd r else 0 := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (Finset.univ.filter fun g => g ∈ C) (p := fun g => g ∈ C)
      (fun g => by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Subgroup.orderOf_coe]
  rw [h1, ← Finset.sum_add_distrib]
  unfold psi
  push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hg
  · rw [Nat.gcd_eq_left (hall g)]
    ring
  · rw [Nat.gcd_eq_left (hout g hg), add_zero]

/-- **M6, the structure in small rank.** Let `V` be a chief factor of rank
`k < q`, where `q` is a lower bound for the primes dividing `|G|`, and let `C`
be the kernel of the action of `G` on `V`.  Then some prime `ℓ` dividing
`|G : C|` makes `(p, ℓ)` a competing pair whose order `d` divides `k`; the index
`|G : C|` is prime to `p`; and elements outside `C` act without nontrivial
fixed points. -/
theorem IsNoncyclicChief.small_rank {q : ℕ} {G : Type u} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) (hmin : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r)
    {Q : Type v} [Group Q] [Finite Q] {φ : G →* Q} {V : Subgroup Q} [V.Normal] {p k : ℕ}
    (h : IsNoncyclicChief φ V p k) (hk : k < q) :
    (∃ ℓ, IsThresholdPair q p ℓ ∧ orderOf (p : ZMod ℓ) ∣ k ∧ ℓ ∣ (chiefAction φ V).ker.index) ∧
      ¬ p ∣ (chiefAction φ V).ker.index ∧
      ∀ g, g ∉ (chiefAction φ V).ker → ∀ v ∈ V, φ g * v = v * φ g → v = 1 := by
  set κ := chiefAction φ V with hκ
  have hk2 := h.two_le
  have hHG : Nat.card κ.range ∣ Nat.card G := Subgroup.card_range_dvd κ
  have hVcomm : ∀ x y : V, x * y = y * x := fun x y => Subtype.ext (h.comm x x.2 y y.2)
  have hVexp : ∀ x : V, x ^ p = 1 := fun x => Subtype.ext (h.pow_eq_one x x.2)
  have hsolH : Group.IsSolvable κ.range :=
    Group.isSolvable_of_surjective κ.rangeRestrict_surjective
  obtain ⟨hcomm, ℓ, hℓ, hℓH, hℓp⟩ := small_rank_mulAut h.prime hVcomm hVexp h.card_eq hk2 κ.range
    hsolH h.irreducible (fun r hr hd => hk.trans_le (hmin r hr (hd.trans hHG)))
  have hfree : ∀ a ∈ κ.range, a ≠ 1 → ∀ v : V, a v = v → v = 1 := fun a ha ha1 v hv =>
    eq_one_of_fixed_of_irreducible h.irreducible hcomm ha ha1 hv
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨hne, hmod⟩ := prime_dvd_card_of_fixedPointFree h.prime h.card_eq (by omega) hfree hℓ hℓH
  have hpow : (p : ZMod ℓ) ^ k = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at this
    exact this
  have hdk : orderOf (p : ZMod ℓ) ∣ k := orderOf_dvd_of_pow_eq_one hpow
  have hd0 : orderOf (p : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [h0] at hdk
    have := Nat.eq_zero_of_zero_dvd hdk
    omega
  have hd1 : orderOf (p : ZMod ℓ) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    apply hℓp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pred h.prime.pos, h1, sub_self]
  have hpG : p ∣ Nat.card G := by
    rw [h.card_eq_mul]
    exact (dvd_pow_self p (by omega)).mul_right _
  refine ⟨⟨ℓ, ⟨h.prime, hℓ, hmin p h.prime hpG, hmin ℓ hℓ (hℓH.trans hHG), hne.symm, by omega⟩,
    hdk, by rwa [Subgroup.index_ker]⟩, ?_, ?_⟩
  · rw [Subgroup.index_ker]
    intro hp
    exact (prime_dvd_card_of_fixedPointFree h.prime h.card_eq (by omega) hfree h.prime hp).1 rfl
  · intro g hg v hv hgv
    have h1 : κ g ⟨v, hv⟩ = ⟨v, hv⟩ := (chiefAction_eq_self_iff φ V g ⟨v, hv⟩).mpr hgv
    exact congrArg Subtype.val (hfree (κ g) ⟨g, rfl⟩ (fun h => hg h) _ h1)

/-- **M6, inequality (6).** In small rank, with `|G| = p ^ (b + k) * n`, `p ∤ n`
and `n' = n / |G : C|`, one has `ψ(G) ≤ S₁ ψ(n) + S₂ ψ(n')`. -/
theorem IsNoncyclicChief.psi_le {q : ℕ} {G : Type u} [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) (hmin : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r)
    {Q : Type v} [Group Q] [Finite Q] {φ : G →* Q} {V : Subgroup Q} [V.Normal] {p k : ℕ}
    (h : IsNoncyclicChief φ V p k) (hk : k < q) :
    ∃ b n n', ¬ p ∣ n ∧ n ≠ 0 ∧ n = n' * (chiefAction φ V).ker.index ∧
      Nat.card G = p ^ (b + k) * n ∧ Nat.card (chiefAction φ V).ker = p ^ (b + k) * n' ∧
      (∀ g : G, orderOf g ∣ p ^ (b + 1) * n) ∧
      (∀ g, g ∉ (chiefAction φ V).ker → orderOf g ∣ p ^ b * n) ∧
      (psi G : ℚ) ≤ gcdSum (p ^ (b + k)) (p ^ b) * psiC n +
        ((gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b)) * psiC n' := by
  classical
  obtain ⟨-, hpm, hfree⟩ := h.small_rank hsol hmin hk
  obtain ⟨b, n, hn, hn0, hr, hG⟩ := h.exists_card_split
  set C := (chiefAction φ V).ker with hC
  have hGc : Nat.card G = p ^ (b + k) * n := by rw [hG]; ring
  have hco : ∀ i, (p ^ i).Coprime C.index := fun i =>
    ((Nat.Prime.coprime_iff_not_dvd h.prime).mpr hpm).pow_left i
  obtain ⟨n', hn'⟩ : C.index ∣ n := by
    have h1 : C.index ∣ Nat.card G := C.index_dvd_card
    rw [hGc] at h1
    exact (hco _).symm.dvd_of_dvd_mul_left h1
  have hCc : Nat.card C = p ^ (b + k) * n' := by
    have h1 := C.card_mul_index
    rw [hGc, hn'] at h1
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero C.index_ne_zero_of_finite) (h1.trans ?_)
    ring
  have hall : ∀ g : G, orderOf g ∣ p ^ (b + 1) * n := fun g => by
    refine (h.orderOf_dvd g).trans (dvd_of_eq ?_)
    rw [hr]
    ring
  have hout : ∀ g, g ∉ C → orderOf g ∣ p ^ b * n := fun g hg => by
    rw [← hr]
    exact h.orderOf_dvd_of_fixedPointFree (hfree g hg)
  refine ⟨b, n, n', hn, hn0, hn'.trans (mul_comm _ _), hGc, hCc, hall, hout, ?_⟩
  rw [psi_eq_sum_gcd_add G C hall hout]
  have hsolC : Group.IsSolvable C := inferInstance
  refine add_le_add ?_ (sum_gcd_sub_gcd_le C hsolC h.prime hn hn0
    ⟨C.index, hn'.trans (mul_comm _ _)⟩ hCc)
  refine (sum_gcd_orderOf_le G hsol (Nat.mul_pos (pow_pos h.prime.pos b)
    (Nat.pos_of_ne_zero hn0))).trans_eq ?_
  rw [hGc, gcdSum_split h.prime hn dvd_rfl]
  push_cast
  rfl

/-- **M6.** A chief factor of rank `k < q` forces `ψ′(G) ≤ c`. -/
theorem psiRatio_le_of_small_rank {q : ℕ} (h3 : 3 ≤ q) {c : ℚ} (hc : IsThresholdMax q c)
    (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r) {Q : Type v} [Group Q] [Finite Q]
    {φ : G →* Q} {V : Subgroup Q} {p k : ℕ} (h : IsNoncyclicChief φ V p k) (hk : k < q) :
    psiRatio G ≤ c := by
  have := h.normal
  obtain ⟨⟨ℓ, hpair, hdk, hℓm⟩, -, -⟩ := h.small_rank hsol hmin hk
  obtain ⟨b, n, n', hn, hn0, hnn', hG, -, -, -, hψ⟩ := h.psi_le hsol hmin hk
  have hp3 : 3 ≤ p := h3.trans hpair.2.2.1
  have hℓ3 : 3 ≤ ℓ := h3.trans hpair.2.2.2.1
  have hk2 := h.two_le
  have hn'0 : n' ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [hnn', zero_mul])
  have hdrop := psiC_div_le_inv_quad_of_prime_dvd_div hn0 ⟨_, hnn'⟩ hpair.2.1 (by
    rw [hnn', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn'0)]
    exact hℓm)
  have p1 : (0 : ℚ) < psiC (p ^ (b + k)) := by exact_mod_cast psiC_pos (pow_pos h.prime.pos _).ne'
  have p2 : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  have hS2 : (0 : ℚ) ≤ (gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [gcdSum_succ_sub h.prime]
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast h.prime.one_lt.le
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ h1 (by omega)))
      (sub_nonneg.mpr (pow_le_pow_right₀ h1 (by omega)))
  have hco : (p ^ (b + k)).Coprime n :=
    ((Nat.Prime.coprime_iff_not_dvd h.prime).mpr hn).pow_left _
  calc psiRatio G
      ≤ ((gcdSum (p ^ (b + k)) (p ^ b) : ℚ) + (psiC n' : ℚ) / psiC n *
          ((gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b))) /
        psiC (p ^ (b + k)) := by
        unfold psiRatio
        rw [← Nat.card_eq_fintype_card, hG, psiC_mul_coprime hco]
        push_cast
        rw [div_le_div_iff₀ (by positivity) p1]
        calc (psi G : ℚ) * psiC (p ^ (b + k)) ≤ _ * psiC (p ^ (b + k)) :=
              mul_le_mul_of_nonneg_right hψ p1.le
          _ = _ := by field_simp
    _ ≤ ((gcdSum (p ^ (b + k)) (p ^ b) : ℚ) + 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) *
          ((gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b))) /
        psiC (p ^ (b + k)) := by gcongr
    _ ≤ thresholdVal p k ℓ := (truncated_ratio_le h.prime hp3 hk2 hℓ3).1
    _ ≤ thresholdVal p (orderOf (p : ZMod ℓ)) ℓ :=
        (thresholdVal_le_of_le hp3 (one_le_two.trans hpair.2.2.2.2.2) hℓ3
          (Nat.le_of_dvd (by omega) hdk)).1
    _ ≤ c := hc.2 p ℓ hpair

/-- **The threshold inequality.** A solvable group of odd order with smallest
prime divisor `q` which is not supersolvable satisfies `ψ′(G) ≤ c`, where `c` is
the largest value over the competing pairs at `q`. -/
theorem psiRatio_le_of_not_isSupersolvable {q : ℕ} (hq : q.Prime) {c : ℚ}
    (hc : IsThresholdMax q c) (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hns : ¬ IsSupersolvable G) : psiRatio G ≤ c := by
  have h3 : 3 ≤ q := by
    have h2 := hq.two_le
    rcases h2.eq_or_lt with h | h
    · exact absurd (by rw [h, ← hmin]; exact Nat.minFac_dvd _) hodd
    · exact h
  have hmin' : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r := fun r hr hd => by
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hr.two_le (by rwa [Nat.card_eq_fintype_card] at hd)
  obtain ⟨Q, _, _, φ, V, p, k, h⟩ := exists_isNoncyclicChief G hsol hns
  rcases Nat.lt_or_ge k q with hk | hk
  · exact psiRatio_le_of_small_rank h3 hc G hsol hmin' h hk
  · exact (psiRatio_lt_of_large_rank hq h3 hc G hsol hmin' h hk).le

end PsiQ2
