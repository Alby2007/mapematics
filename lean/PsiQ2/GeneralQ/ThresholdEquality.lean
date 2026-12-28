import PsiQ2.General.CyclicDropPow
import PsiQ2.GeneralQ.ThresholdBound

/-!
# The supersolvability threshold: the equality case (GT Brief 17, M7)

The groups attaining the threshold are exactly the groups
`(C_p^d ⋊ C_ℓ) × C_j` with `d = ord_ℓ(p)` and `gcd(j, pℓ) = 1`, where `(p, ℓ)`
is a competing pair of largest value.  Together with the inequality of
`GeneralQ/ThresholdBound.lean` this gives `supersolvable_threshold`.
Solvability is a hypothesis, because the odd order theorem is not available in
the pinned mathlib; apart from that explicit hypothesis nothing is assumed.
-/

namespace PsiQ2

universe u v

/-- `G = (C_p^d ⋊ C_ℓ) × C_j` with `d = ord_ℓ(p)` and `gcd(j, pℓ) = 1`. -/
def IsThresholdGroup (p ℓ : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ P K : Subgroup G, P.Normal ∧ Subgroup.IsComplement' P K ∧ IsCyclic K ∧
    Nat.card P = p ^ orderOf (p : ZMod ℓ) ∧ (Nat.card P).Coprime (Nat.card K) ∧
    (∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧ (∀ x ∈ P, x ^ p = 1) ∧
    ℓ ∣ Nat.card K ∧ ¬ ℓ ^ 2 ∣ Nat.card K ∧
    (Subgroup.centralizer (P : Set G)).relIndex K = ℓ

section Value

variable {G : Type u} [Group G]

/-- The action of an element of `K` outside the centraliser of `P` on `P` has
order `ℓ`, if the centraliser has index `ℓ` in `K`. -/
lemma orderOf_conjNormal_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {P K : Subgroup G} [P.Normal]
    (hidx : (Subgroup.centralizer (P : Set G)).relIndex K = ℓ) {y : G} (hy : y ∈ K)
    (hyC : y ∉ Subgroup.centralizer (P : Set G)) :
    orderOf (MulAut.conjNormal y : MulAut P) = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hker : ∀ z : G, (MulAut.conjNormal z : MulAut P) = 1 ↔
      z ∈ Subgroup.centralizer (P : Set G) := by
    intro z
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h x hx
      have h1 := congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)
      rw [MulAut.conjNormal_apply] at h1
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · intro h
      ext x
      rw [MulAut.conjNormal_apply]
      exact mul_inv_eq_iff_eq_mul.mpr (h x x.2).symm
  refine orderOf_eq_prime ?_ (fun h => hyC ((hker y).mp h))
  rw [← map_pow, hker]
  have h1 := ((Subgroup.centralizer (P : Set G)).subgroupOf K).pow_index_mem ⟨y, hy⟩
  rw [show ((Subgroup.centralizer (P : Set G)).subgroupOf K).index = ℓ from hidx] at h1
  exact h1

/-- Elements of `K` outside the centraliser of `P` fix only the identity of `P`,
when `|P| = p ^ d` with `d` the order of `p` modulo `ℓ`. -/
lemma eq_one_of_commute_of_not_mem_centralizer [Finite G] {p ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hne : p ≠ ℓ) {P K : Subgroup G} [P.Normal]
    (hcard : Nat.card P = p ^ orderOf (p : ZMod ℓ))
    (hidx : (Subgroup.centralizer (P : Set G)).relIndex K = ℓ) {y : G} (hy : y ∈ K)
    (hyC : y ∉ Subgroup.centralizer (P : Set G)) {x : G} (hx : x ∈ P) (hxy : x * y = y * x) :
    x = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set a : MulAut P := MulAut.conjNormal y with ha
  have hord : orderOf a = ℓ := orderOf_conjNormal_eq hℓ hidx hy hyC
  have hmod := card_modEq_card_fixed hℓ hord
  obtain ⟨i, hi, he⟩ := exists_card_fixed_eq hp hcard a
  rw [hcard, he] at hmod
  set d := orderOf (p : ZMod ℓ) with hd
  have hp0 : (p : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h).symm
  have h1 : (p : ZMod ℓ) ^ (d - i) = 1 := by
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at h2
    apply mul_right_cancel₀ (pow_ne_zero i hp0)
    rw [← pow_add, Nat.sub_add_cancel hi, h2, one_mul]
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [← hd] at h2
  have hxa : a ⟨x, hx⟩ = ⟨x, hx⟩ := by
    apply Subtype.ext
    rw [ha, MulAut.conjNormal_apply]
    exact mul_inv_eq_iff_eq_mul.mpr hxy.symm
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · rw [hi0, pow_zero, Nat.card_eq_one_iff_unique] at he
    have := he.1
    exact congrArg Subtype.val (congrArg Subtype.val
      (Subsingleton.elim (⟨⟨x, hx⟩, hxa⟩ : {v : P // a v = v}) ⟨1, map_one a⟩))
  · exfalso
    have hdi : d - i = 0 := by
      by_contra h0
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hid : i = d := by omega
    have hall : ∀ v : P, a v = v := by
      have hs : {v : P | a v = v} = Set.univ := by
        apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        rw [Set.ncard_univ, hcard, ← hid, ← he]
        exact le_rfl
      intro v
      have : v ∈ {v : P | a v = v} := by rw [hs]; trivial
      exact this
    have : a = 1 := by
      ext v
      exact congrArg Subtype.val (hall v)
    rw [this, orderOf_one] at hord
    exact hℓ.one_lt.ne hord

/-- The sum of element orders of a finite group of prime exponent `p`. -/
lemma psi_of_pow_eq_one (P : Type u) [Group P] [Fintype P] {p : ℕ} (hp : p.Prime)
    (h : ∀ x : P, x ^ p = 1) : (psi P : ℚ) = Nat.card P * p + (1 - p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ x : P, (orderOf x : ℚ) = p + if x = 1 then (1 - p : ℚ) else 0 := by
    intro x
    split_ifs with hx
    · rw [hx, orderOf_one]
      push_cast
      ring
    · rw [orderOf_eq_prime (h x) hx, add_zero]
  unfold psi
  push_cast
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq' Finset.univ (1 : P), ite_eq_left (Finset.mem_univ _), nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rfl

/-- **M7, (←).** The value of `ψ′` on a threshold group. -/
theorem IsThresholdGroup.psiRatio_eq [Fintype G] {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hne : p ≠ ℓ) (h : IsThresholdGroup p ℓ G) :
    psiRatio G = thresholdVal p (orderOf (p : ZMod ℓ)) ℓ := by
  classical
  obtain ⟨P, K, hP, hcompl, hK, hcard, hcop, hcomm, hexp, hℓK, hℓ2, hidx⟩ := h
  set d := orderOf (p : ZMod ℓ) with hd
  set C := Subgroup.centralizer (P : Set G) with hC
  have hdisj : ∀ x, x ∈ P → x ∈ K → x = 1 := fun x h1 h2 => by
    have := hcompl.disjoint.le_bot (show x ∈ P ⊓ K from ⟨h1, h2⟩)
    exact Subgroup.mem_bot.mp this
  -- orders of products `v * y`
  have hin : ∀ (v : P) (y : K), (y : G) ∈ C →
      orderOf ((v : G) * y) = orderOf v * orderOf y := by
    intro v y hy
    have hc : Commute (v : G) (y : G) := Subgroup.mem_centralizer_iff.mp hy v v.2
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime, Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_natCard v)
      (Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard y) hcop)
  have hout : ∀ (v : P) (y : K), (y : G) ∉ C → orderOf ((v : G) * y) = orderOf y := by
    intro v y hy
    have hmk : ∀ i : ℕ, ((v : G) * y) ^ i * ((y : G) ^ i)⁻¹ ∈ P := by
      intro i
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff (v : G)).mpr v.2, one_mul, mul_inv_cancel]
    rw [← Subgroup.orderOf_coe y]
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      have h1 := hmk (orderOf (y : G))
      rw [pow_orderOf_eq_one, inv_one, mul_one] at h1
      set z := ((v : G) * y) ^ orderOf (y : G) with hz
      have h2 : z * ((v : G) * y) = (v : G) * y * z := by rw [hz, ← pow_succ, ← pow_succ']
      refine eq_one_of_commute_of_not_mem_centralizer hp hℓ hne hcard hidx y.2 hy h1 ?_
      apply mul_left_cancel (a := (v : G))
      rw [← mul_assoc, ← hcomm z h1 v v.2, mul_assoc, h2, mul_assoc]
    · apply orderOf_dvd_of_pow_eq_one
      have h1 := hmk (orderOf ((v : G) * y))
      rw [pow_orderOf_eq_one, one_mul, inv_mem_iff] at h1
      exact hdisj _ h1 (pow_mem y.2 _)
  -- the subgroup of `K` centralising `P`
  let K₀ : Subgroup K := C.subgroupOf K
  have hK₀idx : K₀.index = ℓ := hidx
  have hK₀card : Nat.card K₀ * ℓ = Nat.card K := by rw [← hK₀idx, K₀.card_mul_index]
  have hj0 : Nat.card K₀ ≠ 0 := Nat.card_pos.ne'
  have hℓj : ¬ ℓ ∣ Nat.card K₀ := fun h => hℓ2 (by
    rw [← hK₀card, pow_two]
    exact mul_dvd_mul_right h ℓ)
  have hψK : (psi K : ℚ) = ((ℓ : ℚ) ^ 2 - ℓ + 1) * psiC (Nat.card K₀) := by
    rw [psi_of_cyclic, ← Nat.card_eq_fintype_card, ← hK₀card, mul_comm,
      psiC_mul_coprime ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓj), Nat.cast_mul]
    congr 1
    have h1 := psiC_prime_pow_eq_div hℓ 1
    rw [pow_one] at h1
    rw [h1, div_eq_iff (by positivity)]
    ring
  have hψK₀ : (∑ y : K, if (y : G) ∈ C then (orderOf y : ℚ) else 0) = psiC (Nat.card K₀) := by
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun y : K => (y : G) ∈ C)
      (p := fun y => y ∈ K₀) (fun y => by simp [K₀, Subgroup.mem_subgroupOf])]
    have h1 := psi_of_cyclic K₀
    rw [← Nat.card_eq_fintype_card] at h1
    rw [← h1]
    unfold psi
    push_cast
    exact Finset.sum_congr rfl fun y _ => by rw [Subgroup.orderOf_coe]
  have hψP : (psi P : ℚ) = (p : ℚ) ^ d * p + (1 - p) := by
    rw [psi_of_pow_eq_one P hp fun x => Subtype.ext (hexp x x.2), hcard]
    push_cast
    rfl
  have hψG : (psi G : ℚ) = (p : ℚ) ^ d * psi K + (psi P - (p : ℚ) ^ d) * psiC (Nat.card K₀) := by
    have h1 : (psi G : ℚ) = ∑ x : P × K, (orderOf ((x.1 : G) * x.2) : ℚ) := by
      unfold psi
      push_cast
      exact (Fintype.sum_bijective (fun x : P × K => (x.1 : G) * x.2) hcompl _ _
        fun x => rfl).symm
    have h2 : ∀ y : K, ∑ v : P, (orderOf ((v : G) * y) : ℚ) =
        (p : ℚ) ^ d * orderOf y +
          (psi P - (p : ℚ) ^ d) * (if (y : G) ∈ C then (orderOf y : ℚ) else 0) := by
      intro y
      split_ifs with hy
      · rw [Finset.sum_congr rfl fun v _ => by rw [hin v y hy, Nat.cast_mul], ← Finset.sum_mul]
        have : (psi P : ℚ) = ∑ v : P, (orderOf v : ℚ) := by unfold psi; push_cast; rfl
        rw [this]
        ring
      · rw [Finset.sum_congr rfl fun v _ => by rw [hout v y hy], Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
        push_cast
        ring
    rw [h1, Fintype.sum_prod_type_right, Finset.sum_congr rfl fun y _ => h2 y,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hψK₀]
    unfold psi
    push_cast
    rfl
  have hGcard : Nat.card G = Nat.card P * Nat.card K := hcompl.card_mul_card.symm
  have hj : (0 : ℚ) < psiC (Nat.card K₀) := by exact_mod_cast psiC_pos hj0
  have hψKc : (psiC (Nat.card K) : ℚ) = ((ℓ : ℚ) ^ 2 - ℓ + 1) * psiC (Nat.card K₀) := by
    rw [← hψK, psi_of_cyclic, Nat.card_eq_fintype_card]
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  have hz : (0 : ℚ) < (ℓ : ℚ) ^ 2 - ℓ + 1 := by nlinarith
  unfold psiRatio
  rw [← Nat.card_eq_fintype_card, hGcard, psiC_mul_coprime hcop, hcard, Nat.cast_mul, hψG, hψP,
    hψKc, hψK, psiC_prime_pow_eq_div hp, thresholdVal]
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  have hp2 : (p : ℚ) ^ (2 * d + 1) + 1 ≠ 0 := by positivity
  field_simp
  ring

end Value

/-- A group of order `p ^ k * n`, `p ∤ n`, with at most `p ^ k` elements of order
dividing `p ^ k` has a normal subgroup of order `p ^ k` containing all of them. -/
lemma exists_normal_of_card_pow_le {G : Type u} [Group G] [Finite G] {p k n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ k * n) (hle : {g : G | g ^ p ^ k = 1}.ncard ≤ p ^ k) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p ^ k ∧ ∀ g : G, g ^ p ^ k = 1 → g ∈ P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := k) ⟨n, hcard⟩
  have hsub : (P : Set G) ⊆ {g : G | g ^ p ^ k = 1} := by
    intro x hx
    have h1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : P)))
    rw [hP] at h1
    exact h1
  have heq : (P : Set G) = {g : G | g ^ p ^ k = 1} := by
    apply Set.eq_of_subset_of_ncard_le hsub
    have h1 : (P : Set G).ncard = p ^ k := by
      rw [← Nat.card_coe_set_eq]
      exact hP
    rw [h1]
    exact hle
  have hmem : ∀ g : G, g ^ p ^ k = 1 → g ∈ P := fun g hg => by
    have : g ∈ (P : Set G) := by rw [heq]; exact hg
    exact this
  refine ⟨P, ⟨fun x hx g => hmem _ ?_⟩, hP, hmem⟩
  rw [conj_pow, show x ^ p ^ k = 1 from hsub hx, mul_one, mul_inv_cancel]

/-- **M7, the numerical part of (→).** If `ψ′(G) = c` and `V` is a chief factor of
rank `k < q`, every inequality of M6 is an equality. -/
theorem IsNoncyclicChief.numerics_of_eq {q : ℕ} (h3 : 3 ≤ q) {c : ℚ} (hc : IsThresholdMax q c)
    {G : Type u} [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r) {Q : Type v} [Group Q] [Finite Q]
    {φ : G →* Q} {V : Subgroup Q} [V.Normal] {p k : ℕ} (h : IsNoncyclicChief φ V p k)
    (hk : k < q) (heq : psiRatio G = c) :
    ∃ ℓ n, IsThresholdPair q p ℓ ∧ thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c ∧
      k = orderOf (p : ZMod ℓ) ∧ ¬ p ∣ n ∧ Nat.card G = p ^ k * n ∧
      ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n ∧ (chiefAction φ V).ker.index = ℓ ∧
      ∑ g : G, ((orderOf g).gcd n : ℚ) = gcdSum (Nat.card G) n := by
  classical
  obtain ⟨⟨ℓ, hpair, hdk, hℓm⟩, -, -⟩ := h.small_rank hsol hmin hk
  obtain ⟨b, n, n', hn, hn0, hnn', hG, hC, hall, hout, -⟩ := h.psi_le hsol hmin hk
  set C := (chiefAction φ V).ker with hCdef
  have hp3 : 3 ≤ p := h3.trans hpair.2.2.1
  have hℓ3 : 3 ≤ ℓ := h3.trans hpair.2.2.2.1
  have hk2 := h.two_le
  have hn'0 : n' ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [hnn', zero_mul])
  have hquot : ℓ ∣ n / n' := by
    rw [hnn', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn'0)]
    exact hℓm
  have hdrop := psiC_div_le_inv_quad_of_prime_dvd_div hn0 ⟨_, hnn'⟩ hpair.2.1 hquot
  have p1 : (0 : ℚ) < psiC (p ^ (b + k)) := by exact_mod_cast psiC_pos (pow_pos h.prime.pos _).ne'
  have p2 : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  have hco : (p ^ (b + k)).Coprime n :=
    ((Nat.Prime.coprime_iff_not_dvd h.prime).mpr hn).pow_left _
  have hsolC : Group.IsSolvable C := inferInstance
  have t1 := sum_gcd_orderOf_le G hsol (r := p ^ b * n)
    (Nat.mul_pos (pow_pos h.prime.pos b) (Nat.pos_of_ne_zero hn0))
  have t2 := sum_gcd_sub_gcd_le C hsolC (b := b) h.prime hn hn0 ⟨C.index, hnn'⟩ hC
  have hψ : (psi G : ℚ) ≤ ∑ g : G, ((orderOf g).gcd (p ^ b * n) : ℚ) +
      ((gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b)) * psiC n' := by
    rw [psi_eq_sum_gcd_add G C hall hout]
    exact add_le_add le_rfl t2
  have hS2 : (0 : ℚ) < (gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [gcdSum_succ_sub h.prime]
    have h1 : (1 : ℚ) < p := by exact_mod_cast h.prime.one_lt
    exact mul_pos (sub_pos.mpr (pow_lt_pow_right₀ h1 (by omega)))
      (sub_pos.mpr (pow_lt_pow_right₀ h1 (by omega)))
  have t3 := truncated_ratio_le (b := b) h.prime hp3 hk2 hℓ3
  have t4 := thresholdVal_le_of_le (k := k) hp3 (one_le_two.trans hpair.2.2.2.2.2) hℓ3
    (Nat.le_of_dvd (by omega) hdk)
  have t5 := hc.2 p ℓ hpair
  have hratio : (psi G : ℚ) = c * (psiC (p ^ (b + k)) * psiC n) := by
    rw [← heq]
    unfold psiRatio
    rw [← Nat.card_eq_fintype_card, hG, psiC_mul_coprime hco, Nat.cast_mul,
      div_mul_cancel₀ _ (by positivity)]
  have t1e : (gcdSum (Nat.card G) (p ^ b * n) : ℚ) =
      gcdSum (p ^ (b + k)) (p ^ b) * psiC n := by
    rw [hG, gcdSum_split h.prime hn dvd_rfl, Nat.cast_mul]
  rw [t1e] at t1
  rw [div_le_iff₀ p2] at hdrop
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) with hz
  set S1 : ℚ := (gcdSum (p ^ (b + k)) (p ^ b) : ℚ)
  set S2 : ℚ := (gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - S1
  set X : ℚ := (psiC (p ^ (b + k)) : ℚ)
  set N : ℚ := (psiC n : ℚ)
  set N' : ℚ := (psiC n' : ℚ)
  have u2 : S2 * N' ≤ S2 * (z * N) := mul_le_mul_of_nonneg_left hdrop hS2.le
  have u3 : (S1 + z * S2) / X ≤ c := t3.1.trans (t4.1.trans t5)
  have u4 : (S1 + z * S2) * N ≤ c * (X * N) := by
    rw [div_le_iff₀ p1] at u3
    calc (S1 + z * S2) * N ≤ c * X * N := mul_le_mul_of_nonneg_right u3 p2.le
      _ = c * (X * N) := by ring
  -- all the inequalities are equalities
  have e1 : ∑ g : G, ((orderOf g).gcd (p ^ b * n) : ℚ) = S1 * N := by linarith
  have e2 : S2 * N' = S2 * (z * N) := by linarith
  have e3 : (S1 + z * S2) / X = c := by
    rw [div_eq_iff p1.ne']
    apply mul_right_cancel₀ p2.ne'
    linarith
  have hb0 : b = 0 := by
    by_contra hb
    have := t3.2 hb
    linarith [t4.1]
  have hkd : k = orderOf (p : ZMod ℓ) := by
    by_contra hne
    have := t4.2 (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdk) (Ne.symm hne))
    linarith [t3.1]
  have hval : thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c := by
    apply le_antisymm t5
    linarith [t3.1, t4.1]
  have hN' : N' / N = dropRatio ℓ 1 := by
    rw [dropRatio_eq hpair.2.1 le_rfl, div_eq_iff p2.ne', mul_left_cancel₀ hS2.ne' e2, hz]
    congr 1
    have hℓ1 : (3 : ℚ) ≤ ℓ := by exact_mod_cast hℓ3
    rw [div_eq_div_iff (by nlinarith) (by positivity)]
    norm_num
    ring
  have hℓn : ℓ ∣ n := hℓm.trans ⟨n', hnn'.trans (mul_comm _ _)⟩
  obtain ⟨hfac, hdℓ⟩ := (psiC_div_eq_dropRatio_iff hn0 ⟨_, hnn'⟩ hpair.2.1 hquot le_rfl
    (by rwa [pow_one])).mp hN'
  subst hb0
  refine ⟨ℓ, n, hpair, hval, hkd, hn, by rw [hG, zero_add], hℓn, ?_, ?_, ?_⟩
  · intro h2
    have := (hpair.2.1.pow_dvd_iff_le_factorization hn0).mp h2
    omega
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn'0) (hnn'.symm.trans hdℓ.symm)
  · rw [pow_zero, one_mul] at e1 t1e
    rw [e1, t1e]

/-- **M7, (→).** A group attaining the threshold through a chief factor of rank
`k < q` is a threshold group. -/
theorem IsNoncyclicChief.isThresholdGroup_of_eq {q : ℕ} (h3 : 3 ≤ q) {c : ℚ}
    (hc : IsThresholdMax q c) {G : Type u} [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r) {Q : Type v} [Group Q] [Finite Q]
    {φ : G →* Q} {V : Subgroup Q} {p k : ℕ} (h : IsNoncyclicChief φ V p k)
    (hk : k < q) (heq : psiRatio G = c) :
    ∃ ℓ, IsThresholdPair q p ℓ ∧ thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c ∧
      IsThresholdGroup p ℓ G := by
  classical
  have hVn := h.normal
  obtain ⟨ℓ, n, hpair, hval, hkd, hn, hG, hℓn, hℓ2, hidx, hsum⟩ :=
    h.numerics_of_eq h3 hc hsol hmin hk heq
  refine ⟨ℓ, hpair, hval, ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  have hcop : (p ^ k).Coprime n := ((Nat.Prime.coprime_iff_not_dvd h.prime).mpr hn).pow_left k
  have hNG : n ∣ Nat.card G := ⟨p ^ k, by rw [hG, mul_comm]⟩
  -- the bijection to the cyclic group preserves `gcd (orderOf g, n)`
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hY : Nat.card (Multiplicative (ZMod (Nat.card G))) = Nat.card G := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨f, -, hf⟩ := exists_equiv_sum_orderOf_le G hsol (Multiplicative (ZMod (Nat.card G)))
    hY.symm
  have hgcd : ∀ g, (orderOf g).gcd n = (orderOf (f g)).gcd n := by
    intro g
    have h1 := (hf (fun o => (o.gcd n : ℚ)) (fun a b hab _ => by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn0))
        (Nat.gcd_dvd_gcd_of_dvd_left n hab))).2 (by
      have h0 := sum_orderOf_cyclic (Multiplicative (ZMod (Nat.card G)))
        (fun o => (o.gcd n : ℚ))
      rw [hY] at h0
      refine hsum.trans (Eq.trans ?_ h0.symm)
      unfold gcdSum
      push_cast
      rfl) g
    exact_mod_cast h1
  -- a cyclic subgroup of order `n`
  obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod (Nat.card G)))
  have hg : n ∣ orderOf (f.symm y) := by
    have h1 := hgcd (f.symm y)
    rw [Equiv.apply_symm_apply, hy, hY, Nat.gcd_eq_right hNG] at h1
    exact h1 ▸ Nat.gcd_dvd_left _ _
  set g₀ := f.symm y with hg₀
  let K : Subgroup G := Subgroup.zpowers (g₀ ^ (orderOf g₀ / n))
  have hKcard : Nat.card K = n := by
    rw [Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (orderOf_pos _).ne' hg
  -- a normal subgroup of order `p ^ k`
  have hle : {g : G | g ^ p ^ k = 1}.ncard ≤ p ^ k := by
    have hsub : f '' {g : G | g ^ p ^ k = 1} ⊆
        ((Finset.univ.filter fun y : Multiplicative (ZMod (Nat.card G)) => y ^ p ^ k = 1 :
          Finset _) : Set _) := by
      rintro _ ⟨g, hg, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (orderOf g).gcd n = 1 :=
        Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hg) hcop
      rw [hgcd g] at h1
      have h2 : orderOf (f g) ∣ p ^ k * n :=
        (orderOf_dvd_natCard (f g)).trans (dvd_of_eq (hY.trans hG))
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.Coprime.dvd_of_dvd_mul_right h1 h2)
    rw [← Set.ncard_image_of_injective _ f.injective]
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact IsCyclic.card_pow_eq_one_le (pow_pos h.prime.pos k)
  obtain ⟨P, hPn, hPcard, hPmem⟩ := exists_normal_of_card_pow_le h.prime hG hle
  have hcopPK : (Nat.card P).Coprime (Nat.card K) := by rwa [hPcard, hKcard]
  have hcompl : Subgroup.IsComplement' P K :=
    Subgroup.isComplement'_of_coprime (by rw [hPcard, hKcard, hG]) hcopPK
  -- `P` maps isomorphically onto `V`
  have hr : V.index * Nat.card φ.ker = n := by
    have h1 := h.card_eq_mul
    rw [hG] at h1
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos h.prime.pos k) h1).symm
  have hPpow : ∀ x ∈ P, x ^ p ^ k = 1 := fun x hx => by
    have h1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : P)))
    rw [hPcard] at h1
    exact h1
  have hker : ∀ x ∈ P, φ x = 1 → x = 1 := by
    intro x hx hx1
    have h1 : orderOf x ∣ Nat.card φ.ker := by
      rw [← Subgroup.orderOf_mk x (show x ∈ φ.ker from hx1)]
      exact orderOf_dvd_natCard _
    have h2 := Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one (hPpow x hx))
      (h1.trans ⟨V.index, by rw [← hr, mul_comm]⟩)
    exact orderOf_eq_one_iff.mp h2
  have hPV : ∀ x ∈ P, φ x ∈ V := by
    intro x hx
    rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
    refine Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one ?_)
      ((orderOf_dvd_natCard _).trans ⟨Nat.card φ.ker, hr.symm⟩)
    rw [← QuotientGroup.mk_pow, ← map_pow, hPpow x hx, map_one, QuotientGroup.mk_one]
  have hsurj : ∀ v ∈ V, ∃ x ∈ P, φ x = v := by
    have hmap : P.map φ = V := by
      refine Subgroup.eq_of_le_of_card_ge ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hPV x hx
      · rw [h.card_eq, ← hPcard]
        refine (Nat.card_congr (Equiv.ofBijective (φ.subgroupMap P)
          ⟨?_, φ.subgroupMap_surjective P⟩)).le
        rw [injective_iff_map_eq_one]
        intro x hx
        exact Subtype.ext (hker x x.2 (congrArg Subtype.val hx))
    intro v hv
    rw [← hmap] at hv
    exact hv
  have hcomm_of : ∀ g, ∀ x ∈ P, φ g * φ x = φ x * φ g → g * x = x * g := by
    intro g x hx hgx
    have h1 : g * x * g⁻¹ * x⁻¹ ∈ P := mul_mem (hPn.conj_mem x hx g) (inv_mem hx)
    have h2 := hker _ h1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hgx, mul_inv_cancel_right, mul_inv_cancel])
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  have hcent : Subgroup.centralizer (P : Set G) = (chiefAction φ V).ker := by
    ext g
    rw [Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
    constructor
    · intro hg
      ext v
      obtain ⟨x, hx, hxv⟩ := hsurj v v.2
      have h1 : chiefAction φ V g v = v := by
        rw [chiefAction_eq_self_iff, ← hxv, ← map_mul, ← map_mul, hg x hx]
      exact congrArg Subtype.val h1
    · intro hg x hx
      refine (hcomm_of g x hx ?_).symm
      have h1 : chiefAction φ V g ⟨φ x, hPV x hx⟩ = ⟨φ x, hPV x hx⟩ := by rw [hg]; rfl
      exact (chiefAction_eq_self_iff φ V g _).mp h1
  refine ⟨P, K, hPn, hcompl, inferInstance, by rw [hPcard, ← hkd], hcopPK, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx y hy => hcomm_of x y hy (h.comm _ (hPV x hx) _ (hPV y hy))
  · intro x hx
    exact hker _ (pow_mem hx p) (by rw [map_pow, h.pow_eq_one _ (hPV x hx)])
  · rwa [hKcard]
  · rwa [hKcard]
  · have h1 : P ≤ Subgroup.centralizer (P : Set G) := fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun y hy =>
        hcomm_of y x hx (h.comm _ (hPV y hy) _ (hPV x hx))
    have h2 : Subgroup.centralizer (P : Set G) ⊔ K = ⊤ :=
      top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le_sup_right h1 K)
    rw [← Subgroup.relIndex_sup_left, h2, Subgroup.relIndex_top_right, hcent, hidx]

/-- **The supersolvability threshold for odd order.** Let `c` be the largest value
of `ψ′(C_p^d ⋊ C_ℓ)` over the competing pairs at `q`.  A solvable group of odd
order with smallest prime divisor `q` which is not supersolvable has
`ψ′(G) ≤ c`, and equality holds exactly for the groups `(C_p^d ⋊ C_ℓ) × C_j`
with `(p, ℓ)` a pair of value `c` and `gcd(j, pℓ) = 1`. -/
theorem supersolvable_threshold {q : ℕ} (hq : q.Prime) {c : ℚ} (hc : IsThresholdMax q c)
    (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ c ∧
      (psiRatio G = c ↔
        ∃ p ℓ, IsThresholdPair q p ℓ ∧
          thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c ∧ IsThresholdGroup p ℓ G) := by
  refine ⟨psiRatio_le_of_not_isSupersolvable hq hc G hsol hodd hmin hns, fun heq => ?_, ?_⟩
  · have h3 : 3 ≤ q := by
      rcases hq.two_le.eq_or_lt with h | h
      · exact absurd (by rw [h, ← hmin]; exact Nat.minFac_dvd _) hodd
      · exact h
    have hmin' : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r := fun r hr hd => by
      rw [← hmin]
      exact Nat.minFac_le_of_dvd hr.two_le (by rwa [Nat.card_eq_fintype_card] at hd)
    obtain ⟨Q, _, _, φ, V, p, k, h⟩ := exists_isNoncyclicChief G hsol hns
    rcases Nat.lt_or_ge k q with hk | hk
    · exact ⟨p, h.isThresholdGroup_of_eq h3 hc hsol hmin' hk heq⟩
    · exact absurd heq (psiRatio_lt_of_large_rank hq h3 hc G hsol hmin' h hk).ne
  · rintro ⟨p, ℓ, hpair, hval, hG⟩
    rw [hG.psiRatio_eq hpair.1 hpair.2.1 hpair.2.2.2.2.1, hval]

/-- **The criterion form.** A solvable group of odd order with smallest prime
divisor `q` and `ψ′(G) > c` is supersolvable. -/
theorem isSupersolvable_of_threshold_lt {q : ℕ} (hq : q.Prime) {c : ℚ} (hc : IsThresholdMax q c)
    (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (h : c < psiRatio G) : IsSupersolvable G := by
  by_contra hns
  exact absurd (psiRatio_le_of_not_isSupersolvable hq hc G hsol hodd hmin hns) (not_le.mpr h)

end PsiQ2
