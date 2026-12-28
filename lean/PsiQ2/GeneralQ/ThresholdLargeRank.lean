import PsiQ2.General.ChiefFactor
import PsiQ2.GeneralQ.ThresholdVal

/-!
# The threshold bound for chief factors of large rank (GT Brief 17, M5)

If `G` is solvable of odd order with smallest prime divisor `q`, and `G` has a
non-cyclic chief factor of rank `k ≥ q`, then `ψ′(G)` is strictly below the
threshold.  The case `p = k = q = 3` needs a separate argument with the
elements of order `13`.  Unconditional.
-/

namespace PsiQ2

universe u v

/-- The order of `G` split at the prime of a non-cyclic chief factor. -/
lemma IsNoncyclicChief.exists_card_split {G : Type u} [Group G] [Finite G] {Q : Type v} [Group Q]
    {φ : G →* Q} {V : Subgroup Q} {p k : ℕ} (h : IsNoncyclicChief φ V p k) :
    ∃ b n, ¬ p ∣ n ∧ n ≠ 0 ∧ V.index * Nat.card φ.ker = p ^ b * n ∧
      Nat.card G = p ^ k * (p ^ b * n) := by
  have hc := h.card_eq_mul
  have h0 : V.index * Nat.card φ.ker ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    exact Nat.card_pos.ne' hc
  obtain ⟨b, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p h.prime.ne_one
  refine ⟨b, n, hn, ?_, he, by rw [hc, he]⟩
  rintro rfl
  exact hn (dvd_zero p)

/-- If `d ∣ l ^ (e + 1) * m` and `l ^ (e + 1) ∤ d` then `d ∣ l ^ e * m`. -/
lemma dvd_of_not_pow_succ_dvd {l e m d : ℕ} (hl : l.Prime)
    (hd : d ∣ l ^ (e + 1) * m) (h : ¬ l ^ (e + 1) ∣ d) : d ∣ l ^ e * m := by
  obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hl).mp hx
  have : i ≠ e + 1 := by
    rintro rfl
    exact h (dvd_mul_right _ _)
  exact mul_dvd_mul (pow_dvd_pow l (by omega)) hy

section Three

variable {V : Type u} [Group V] [Finite V]

/-- An automorphism of prime order `l ≠ 2, 3` of a group of order `27` has order
`13` and no nontrivial fixed points. -/
lemma order_thirteen_of_card_twentySeven (hcard : Nat.card V = 3 ^ 3) {l : ℕ} (hl : l.Prime)
    (h2 : l ≠ 2) (h3 : l ≠ 3) {a : MulAut V} (ha : orderOf a = l) :
    l = 13 ∧ ∀ v, a v = v → v = 1 := by
  have hmod := card_modEq_card_fixed hl ha
  obtain ⟨j, hj, he⟩ := exists_card_fixed_eq Nat.prime_three hcard a
  rw [hcard, he] at hmod
  have hj3 : j ≠ 3 := by
    rintro rfl
    have h1 : ∀ v, a v = v := by
      have hs : {v : V | a v = v} = Set.univ := by
        apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        rw [Set.ncard_univ, hcard, ← he]
        exact le_rfl
      intro v
      have : v ∈ {v : V | a v = v} := by rw [hs]; trivial
      exact this
    have : a = 1 := by ext v; exact h1 v
    rw [this, orderOf_one] at ha
    exact hl.one_lt.ne ha
  have hdvd : l ∣ 3 ^ 3 - 3 ^ j :=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by norm_num) hj)).mp hmod.symm
  have hj0 : j = 0 ∧ l = 13 := by
    have hcase : ∀ s t : ℕ, l ∣ 2 ^ s * 3 ^ t → False := by
      intro s t h
      rcases (Nat.Prime.dvd_mul hl).mp h with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow h))
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      have h26 : l ∣ 2 * 13 := by simpa using hdvd
      rcases (Nat.Prime.dvd_mul hl).mp h26 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h) h2
      · exact (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h
    · exact (hcase 3 1 (by simpa using hdvd)).elim
    · exact (hcase 1 2 (by simpa using hdvd)).elim
  obtain ⟨rfl, rfl⟩ := hj0
  refine ⟨rfl, fun v hv => ?_⟩
  rw [pow_zero, Nat.card_eq_one_iff_unique] at he
  have := he.1
  exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : {v : V // a v = v}) ⟨1, map_one a⟩)

/-- An irreducible group of automorphisms, of odd order, of an elementary
abelian group of order `27` has order divisible by `13`. -/
lemma thirteen_dvd_card_of_irreducible (hcard : Nat.card V = 3 ^ 3) (hexp : ∀ x : V, x ^ 3 = 1)
    {H : Subgroup (MulAut V)} (hodd : ¬ 2 ∣ Nat.card H)
    (hirr : ∀ W : Subgroup V, (∀ a ∈ H, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) :
    13 ∣ Nat.card H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hall : ∀ l : ℕ, l.Prime → l ∣ Nat.card H → l = 3
  · exfalso
    have hP : IsPGroup 3 H := by
      rw [IsPGroup.iff_card]
      exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {l} => hall l⟩
    obtain ⟨v, hv, hv1⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point V
      (by rw [hcard]; norm_num) (a := 1) (fun a => map_one a.1)
    have hfix : ∀ a ∈ H, a v = v := fun a ha => hv ⟨a, ha⟩
    rcases hirr (Subgroup.zpowers v) (fun a ha w hw => by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      rw [map_zpow, hfix a ha]
      exact hw) with h | h
    · exact hv1 (Subgroup.zpowers_eq_bot.mp h).symm
    · have h1 : orderOf v = 3 ^ 3 := by rw [← Nat.card_zpowers, h, Subgroup.card_top, hcard]
      have h2 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (hexp v))
      omega
  · push Not at hall
    obtain ⟨l, hl, hlH, hl3⟩ := hall
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) l hlH
    have h2 : l ≠ 2 := by
      rintro rfl
      exact hodd hlH
    have h13 := (order_thirteen_of_card_twentySeven hcard hl h2 hl3
      (a := (a : MulAut V)) (by rw [Subgroup.orderOf_coe, ha])).1
    rwa [h13] at hlH

end Three

/-- **M5, the case `p = k = 3`.** -/
theorem psiRatio_lt_of_chief_three_three (G : Type u) [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) (hodd : ¬ 2 ∣ Nat.card G) {Q : Type v} [Group Q] [Finite Q]
    {φ : G →* Q} {V : Subgroup Q} (h : IsNoncyclicChief φ V 3 3) :
    psiRatio G < 271 / 3647 := by
  have hVn := h.normal
  have h13p : Nat.Prime 13 := by norm_num
  obtain ⟨b, n, hn, hn0, hr, hG⟩ := h.exists_card_split
  set κ := chiefAction φ V with hκ
  have hHG : Nat.card κ.range ∣ Nat.card G := Subgroup.card_range_dvd κ
  have h13 : 13 ∣ Nat.card κ.range :=
    thirteen_dvd_card_of_irreducible h.card_eq (fun x => Subtype.ext (h.pow_eq_one x x.2))
      (fun h2 => hodd (h2.trans hHG)) h.irreducible
  -- split off the `13`-part of `n`
  have h13n : 13 ∣ n := by
    have h1 := h13.trans hHG
    rw [hG] at h1
    have hco : Nat.Coprime 13 3 := by norm_num
    exact (hco.pow_right b).dvd_of_dvd_mul_left ((hco.pow_right 3).dvd_of_dvd_mul_left h1)
  obtain ⟨e', n₀, hn₀, hne⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 13 (by norm_num)
  obtain ⟨e, rfl⟩ : ∃ e, e' = e + 1 := by
    refine ⟨e' - 1, ?_⟩
    have : e' ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hne
      exact hn₀ (hne ▸ h13n)
    omega
  have hn₀0 : n₀ ≠ 0 := by
    rintro rfl
    exact hn₀ (dvd_zero _)
  -- every element order divides `3 ^ b * n` or `3 ^ (b + 1) * (n / 13)`
  have hord : ∀ g : G, orderOf g ∣ 3 ^ b * n ∨ orderOf g ∣ 3 ^ (b + 1) * (13 ^ e * n₀) := by
    intro g
    by_cases hg : 13 ∣ orderOf (κ g)
    · left
      rw [← hr]
      apply h.orderOf_dvd_of_fixedPointFree
      intro v hv hgv
      have h1 : κ g ⟨v, hv⟩ = ⟨v, hv⟩ := (chiefAction_eq_self_iff φ V g ⟨v, hv⟩).mpr hgv
      have h2 : orderOf (κ g ^ (orderOf (κ g) / 13)) = 13 :=
        orderOf_pow_orderOf_div (orderOf_pos _).ne' hg
      have h3 : (κ g ^ (orderOf (κ g) / 13)) ⟨v, hv⟩ = ⟨v, hv⟩ := by
        have hs : κ g ∈ MulAction.stabilizer (MulAut V) (⟨v, hv⟩ : V) := h1
        exact pow_mem hs _
      exact congrArg Subtype.val ((order_thirteen_of_card_twentySeven h.card_eq h13p (by norm_num)
        (by norm_num) h2).2 _ h3)
    · right
      have h1 : orderOf g ∣ 13 ^ (e + 1) * (3 ^ (b + 1) * n₀) := by
        refine (h.orderOf_dvd g).trans (dvd_of_eq ?_)
        rw [hr, hne]
        ring
      have h2 : ¬ 13 ^ (e + 1) ∣ orderOf g := by
        intro h2
        have h3 : orderOf g ∣ orderOf (κ g) * Nat.card κ.ker := by
          apply orderOf_dvd_of_pow_eq_one
          have h4 : g ^ orderOf (κ g) ∈ κ.ker := by
            rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
          have h5 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h4⟩ : κ.ker)))
          rw [Subgroup.coe_pow, ← pow_mul, Subgroup.coe_one] at h5
          exact h5
        have h4 : 13 ^ (e + 1) ∣ Nat.card κ.ker :=
          (((Nat.Prime.coprime_iff_not_dvd h13p).mpr hg).pow_left _).dvd_of_dvd_mul_left
            (h2.trans h3)
        have h5 : 13 ^ (e + 1) * 13 ∣ 13 ^ (e + 1) * (3 ^ 3 * (3 ^ b * n₀)) := by
          refine (mul_dvd_mul h4 h13).trans (dvd_of_eq ?_)
          rw [← Subgroup.index_ker, Subgroup.card_mul_index, hG, hne]
          ring
        have h6 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h5
        have hco : Nat.Coprime 13 3 := by norm_num
        exact hn₀ ((hco.pow_right b).dvd_of_dvd_mul_left ((hco.pow_right 3).dvd_of_dvd_mul_left h6))
      refine (dvd_of_not_pow_succ_dvd h13p h1 h2).trans (dvd_of_eq ?_)
      ring
  have hr1 : 0 < 3 ^ b * n := by positivity
  have hr2 : 0 < 3 ^ (b + 1) * (13 ^ e * n₀) := by positivity
  have hsum : (psi G : ℚ) ≤ gcdSum (Nat.card G) (3 ^ b * n) +
      gcdSum (Nat.card G) (3 ^ (b + 1) * (13 ^ e * n₀)) := by
    refine le_trans ?_ (add_le_add (sum_gcd_orderOf_le G hsol hr1) (sum_gcd_orderOf_le G hsol hr2))
    rw [← Finset.sum_add_distrib]
    unfold psi
    push_cast
    refine Finset.sum_le_sum fun g _ => ?_
    rcases hord g with h1 | h1
    · rw [Nat.gcd_eq_left h1]
      exact le_add_of_nonneg_right (by positivity)
    · rw [Nat.gcd_eq_left h1]
      exact le_add_of_nonneg_left (by positivity)
  have hcop : ∀ i, (3 ^ i).Coprime n := fun i =>
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn).pow_left i
  have hcop13 : (13 ^ (e + 1)).Coprime n₀ :=
    ((Nat.Prime.coprime_iff_not_dvd h13p).mpr hn₀).pow_left _
  have hGc : Nat.card G = 3 ^ (b + 3) * n := by rw [hG]; ring
  have e1 : gcdSum (Nat.card G) (3 ^ b * n) = gcdSum (3 ^ (b + 3)) (3 ^ b) * psiC n := by
    rw [hGc, gcdSum_split Nat.prime_three hn dvd_rfl]
  have hdn : 13 ^ e * n₀ ∣ n := by
    rw [hne]
    exact mul_dvd_mul (pow_dvd_pow 13 e.le_succ) dvd_rfl
  have e2 : gcdSum (Nat.card G) (3 ^ (b + 1) * (13 ^ e * n₀)) =
      gcdSum (3 ^ (b + 1 + 2)) (3 ^ (b + 1)) * (gcdSum (13 ^ (e + 1)) (13 ^ e) * psiC n₀) := by
    rw [hGc, gcdSum_mul (hcop _), gcdSum_mul_right ((hcop _).coprime_dvd_right hdn),
      mul_comm (3 ^ (b + 1)), gcdSum_mul_right (hcop _).symm]
    congr 1
    conv_lhs => rw [hne]
    exact gcdSum_split h13p hn₀ dvd_rfl
  have e3 : psiC n = psiC (13 ^ (e + 1)) * psiC n₀ := by rw [hne, psiC_mul_coprime hcop13]
  have l1 := gcdSum_prime_pow_div_lt Nat.prime_three b 3
  have l2 := gcdSum_prime_pow_div_lt Nat.prime_three (b + 1) 2
  have l3 := gcdSum_prime_pow_div_lt h13p e 1
  have p1 : (0 : ℚ) < psiC (3 ^ (b + 3)) := by exact_mod_cast psiC_pos (by positivity)
  have p2 : (0 : ℚ) < psiC (13 ^ (e + 1)) := by exact_mod_cast psiC_pos (by positivity)
  have p3 : (0 : ℚ) < psiC n₀ := by exact_mod_cast psiC_pos hn₀0
  rw [show b + 1 + 2 = b + 3 by ring] at l2 e2
  rw [e1, e2, e3] at hsum
  unfold psiRatio
  rw [← Nat.card_eq_fintype_card, hGc, psiC_mul_coprime (hcop _), e3]
  push_cast at hsum ⊢
  set A := (gcdSum (3 ^ (b + 3)) (3 ^ b) : ℚ)
  set B := (gcdSum (3 ^ (b + 3)) (3 ^ (b + 1)) : ℚ)
  set C := (gcdSum (13 ^ (e + 1)) (13 ^ e) : ℚ)
  set X := (psiC (3 ^ (b + 3)) : ℚ)
  set Y := (psiC (13 ^ (e + 1)) : ℚ)
  set Z := (psiC n₀ : ℚ)
  have hC0 : 0 ≤ C / Y := by positivity
  calc (psi G : ℚ) / (X * (Y * Z)) ≤ (A * (Y * Z) + B * (C * Z)) / (X * (Y * Z)) := by gcongr
    _ = A / X + B / X * (C / Y) := by field_simp
    _ ≤ (3 + 1) / 3 ^ (3 + 1) + (3 + 1) / 3 ^ (2 + 1) * ((13 + 1) / 13 ^ (1 + 1)) := by
        push_cast at l1 l2 l3
        exact add_le_add l1.le (mul_le_mul l2.le l3.le hC0 (by positivity))
    _ < 271 / 3647 := by norm_num

/-- `(p + 1) / p ^ k ≤ (p + 1) / p ^ m` for `m ≤ k`. -/
lemma succ_div_pow_anti {p m k : ℕ} (hp : 1 ≤ p) (h : m ≤ k) :
    ((p : ℚ) + 1) / (p : ℚ) ^ k ≤ ((p : ℚ) + 1) / (p : ℚ) ^ m := by
  have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have h2 := pow_le_pow_right₀ h1 h
  gcongr

/-- **M5.** A chief factor of rank `k ≥ q`, where `q ≥ 3` is a lower bound for the
prime divisors of `|G|`, forces `ψ′(G)` to be strictly below the threshold. -/
theorem psiRatio_lt_of_large_rank {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) {c : ℚ}
    (hc : IsThresholdMax q c) (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → q ≤ r) {Q : Type v} [Group Q] [Finite Q]
    {φ : G →* Q} {V : Subgroup Q} {p k : ℕ} (h : IsNoncyclicChief φ V p k) (hk : q ≤ k) :
    psiRatio G < c := by
  obtain ⟨b, n, hn, hn0, hr, hG⟩ := h.exists_card_split
  have hpq : q ≤ p := hmin p h.prime (by rw [hG]; exact (dvd_pow_self p (by omega)).mul_right _)
  have h5 : psiRatio G < (p + 1) / (p : ℚ) ^ k :=
    psiRatio_lt_of_orderOf_dvd G hsol h.prime hn hn0 (by omega) hG fun g => by
      rw [← hr]
      exact h.orderOf_dvd g
  rcases Nat.lt_or_ge q 5 with hq5 | hq5
  · have hq3 : q = 3 := by
      rcases (by omega : q = 3 ∨ q = 4) with h | h
      · exact h
      · subst h; exact absurd hq (by norm_num)
    subst hq3
    have hc3 : (271 / 3647 : ℚ) ≤ c := by
      have h1 := hc.2 5 3 isThresholdPair_five_three.1
      rwa [isThresholdPair_five_three.2, thresholdVal_five_two_three] at h1
    refine lt_of_lt_of_le ?_ hc3
    rcases Nat.lt_or_ge p 5 with hp5 | hp5
    · have hp3 : p = 3 := by
        rcases (by omega : p = 3 ∨ p = 4) with h' | h'
        · exact h'
        · subst h'; exact absurd h.prime (by norm_num)
      subst hp3
      rcases Nat.lt_or_ge k 4 with hk4 | hk4
      · obtain rfl : k = 3 := by omega
        refine psiRatio_lt_of_chief_three_three G hsol (fun h2 => ?_) h
        have := hmin 2 Nat.prime_two h2
        omega
      · refine h5.trans_le ((succ_div_pow_anti (by norm_num) hk4).trans ?_)
        norm_num
    · refine h5.trans_le ((succ_div_pow_anti (by omega) hk).trans ?_)
      have hx : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (25 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
      have h2 : 25 * (p : ℚ) ≤ (p : ℚ) ^ 3 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith
  · obtain ⟨ℓ, hpair, hd⟩ := exists_isThresholdPair_of_five_le hq hq5
    have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
    have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast h3.trans hpq
    calc psiRatio G < (p + 1) / (p : ℚ) ^ k := h5
      _ ≤ (p + 1) / (p : ℚ) ^ (q - 2 + 2) := succ_div_pow_anti (by omega) (by omega)
      _ ≤ 1 / (p : ℚ) ^ (q - 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ 1 / (q : ℚ) ^ (q - 2) := by
          have : (q : ℚ) ≤ p := by exact_mod_cast hpq
          gcongr
      _ ≤ 1 / (q : ℚ) ^ orderOf (q : ZMod ℓ) := by
          have := pow_le_pow_right₀ hq1 hd
          gcongr
      _ < thresholdVal q (orderOf (q : ZMod ℓ)) ℓ :=
          one_div_pow_lt_thresholdVal h3 (h3.trans hpair.2.2.2.1)
            (one_le_two.trans hpair.2.2.2.2.2)
      _ ≤ c := hc.2 q ℓ hpair

end PsiQ2
