import PsiQ2.GeneralQ.ThresholdThree

/-!
# The supersolvability threshold when `2q - 1` is prime (GT Brief 18)

Let `q` be an odd prime for which `2q - 1` is also prime. Then the largest value
over the competing pairs at `q` is `thresholdVal (2q - 1) 2 q`, and it is reached
only by the pair `(2q - 1, q)`, that is by `C_{2q-1}² ⋊ C_q`. This is a corollary
of `supersolvable_threshold`. It is stated for those `q` only, and nothing is
claimed about how many there are. Unconditional.
-/

namespace PsiQ2

universe u

/-- The first part of the value at `d = 2` decreases strictly in `p`. -/
private lemma main_part_lt {x y : ℚ} (hy : 3 ≤ y) (hxy : y < x) :
    (x + 1) * x ^ 2 / (x ^ 5 + 1) < (y + 1) * y ^ 2 / (y ^ 5 + 1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℚ, 0 ≤ s ∧ y = 3 + s := ⟨y - 3, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℚ, 0 < t ∧ x = 3 + s + t := ⟨x - (3 + s), by linarith, by ring⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  ring_nf
  positivity

/-- The second part of the value at `d = 2` decreases strictly in `p`. -/
private lemma drop_part_lt {x y : ℚ} (hy : 3 ≤ y) (hxy : y < x) :
    (x ^ 2 - 1) ^ 2 / (x ^ 5 + 1) < (y ^ 2 - 1) ^ 2 / (y ^ 5 + 1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℚ, 0 ≤ s ∧ y = 3 + s := ⟨y - 3, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℚ, 0 < t ∧ x = 3 + s + t := ⟨x - (3 + s), by linarith, by ring⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  ring_nf
  positivity

private lemma thresholdVal_two_eq (p ℓ : ℕ) :
    thresholdVal p 2 ℓ = ((p : ℚ) + 1) * (p : ℚ) ^ 2 / ((p : ℚ) ^ 5 + 1) +
      ((p : ℚ) ^ 2 - 1) ^ 2 / ((p : ℚ) ^ 5 + 1) * (1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)) := by
  rw [thresholdVal_eq]
  ring

/-- At `d = 2` the value decreases strictly in `p`. -/
private lemma thresholdVal_two_lt_left {p p' ℓ : ℕ} (hp : 3 ≤ p) (h : p < p') (hℓ : 3 ≤ ℓ) :
    thresholdVal p' 2 ℓ < thresholdVal p 2 ℓ := by
  have h3 : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have h' : (p : ℚ) < p' := by exact_mod_cast h
  rw [thresholdVal_two_eq, thresholdVal_two_eq]
  exact add_lt_add (main_part_lt h3 h')
    (mul_lt_mul_of_pos_right (drop_part_lt h3 h') (drop_pos_le hℓ).1)

/-- At `d = 2` the value decreases strictly in `ℓ`. -/
private lemma thresholdVal_two_lt_right {p ℓ ℓ' : ℕ} (hp : 3 ≤ p) (hℓ : 3 ≤ ℓ) (h : ℓ < ℓ') :
    thresholdVal p 2 ℓ' < thresholdVal p 2 ℓ := by
  have h3 : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hl : (3 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  have h' : (ℓ : ℚ) < ℓ' := by exact_mod_cast h
  rw [thresholdVal_two_eq, thresholdVal_two_eq]
  have h1 : 0 < ((p : ℚ) ^ 2 - 1) ^ 2 / ((p : ℚ) ^ 5 + 1) := by
    have : 0 < (p : ℚ) ^ 2 - 1 := by nlinarith
    positivity
  have h2 : 1 / ((ℓ' : ℚ) ^ 2 - ℓ' + 1) < 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) :=
    one_div_lt_one_div_of_lt (by nlinarith) (by nlinarith)
  exact add_lt_add_right (mul_lt_mul_of_pos_left h2 h1) _

/-- The pair `(2q - 1, q)` competes at `q`, and `2q - 1` has order `2` modulo `q`. -/
private lemma isThresholdPair_two_mul_sub_one {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime) :
    IsThresholdPair q (2 * q - 1) q ∧ orderOf ((2 * q - 1 : ℕ) : ZMod q) = 2 := by
  have hfact : Fact (2 < q) := ⟨by omega⟩
  have hcast : ((2 * q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hord : orderOf ((2 * q - 1 : ℕ) : ZMod q) = 2 := by
    rw [hcast]
    exact orderOf_eq_prime (by ring) ZMod.neg_one_ne_one
  exact ⟨⟨hp0, hq, by omega, le_rfl, by omega, hord.ge⟩, hord⟩

/-- The lower bound `1 / (4q²)` for the value of the pair `(2q - 1, q)`. -/
private lemma one_div_lt_thresholdVal_two_mul_sub_one {q : ℕ} (h3 : 3 ≤ q) :
    1 / (4 * (q : ℚ) ^ 2) < thresholdVal (2 * q - 1) 2 q := by
  have hx : (3 : ℚ) ≤ ((2 * q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 3 ≤ 2 * q - 1)
  have he : 4 * (q : ℚ) ^ 2 = (((2 * q - 1 : ℕ) : ℚ) + 1) ^ 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [thresholdVal_two_eq, he]
  set x : ℚ := ((2 * q - 1 : ℕ) : ℚ)
  have h1 : 0 ≤ (x ^ 2 - 1) ^ 2 / (x ^ 5 + 1) * (1 / ((q : ℚ) ^ 2 - q + 1)) :=
    mul_nonneg (by positivity) (drop_pos_le h3).1.le
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right h1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have h2 : (x + 1) * x ^ 2 * (x + 1) ^ 2 - 1 * (x ^ 5 + 1) =
      3 * x ^ 4 + 3 * x ^ 3 + (x ^ 2 - 1) := by ring
  rw [h2]
  have h4 : 0 < x ^ 2 - 1 := by nlinarith
  positivity

/-- For `q ≥ 7` every competing pair with `d ≥ 3` has value below `1 / (4q²)`. -/
private lemma thresholdVal_lt_of_three_le {q p d ℓ : ℕ} (h7 : 7 ≤ q) (hp : q ≤ p) (hℓ : q ≤ ℓ)
    (hd : 3 ≤ d) : thresholdVal p d ℓ < 1 / (4 * (q : ℚ) ^ 2) := by
  refine ((thresholdVal_le_of_le (by omega) (by norm_num) (by omega) hd).1.trans
    (thresholdVal_le (by omega) (by omega))).trans_lt ?_
  have hq : (7 : ℚ) ≤ q := by exact_mod_cast h7
  have hqp : (q : ℚ) ≤ p := by exact_mod_cast hp
  have hql : (q : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  have hz0 := (drop_pos_le (show 3 ≤ ℓ by omega)).1
  have hz : (q : ℚ) ^ 2 * (1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)) ≤ 7 / 6 := by
    rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)
  set x : ℚ := (p : ℚ)
  set y : ℚ := (q : ℚ)
  have hx : 7 ≤ x := hq.trans hqp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : y ^ 2 * (x + 1) ≤ x ^ 2 * (x + 1) := by gcongr
  have h2 : y ^ 2 * z * (x ^ 2 - 1) ≤ 7 / 6 * (x ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right hz (by nlinarith)
  have h3 : 4 * (x ^ 2 * (x + 1)) + 4 * (7 / 6 * (x ^ 2 - 1)) < x ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg x) (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)),
      mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  calc (1 + (x - 1) * z) * (x + 1) * (4 * y ^ 2)
      = 4 * (y ^ 2 * (x + 1)) + 4 * (y ^ 2 * z * (x ^ 2 - 1)) := by ring
    _ ≤ 4 * (x ^ 2 * (x + 1)) + 4 * (7 / 6 * (x ^ 2 - 1)) := by linarith
    _ < 1 * x ^ (3 + 1) := by rw [one_mul]; exact h3

/-- If an odd prime `p` has order `2` modulo an odd prime `ℓ`, then `p ≥ 2ℓ - 1`. -/
private lemma two_mul_sub_one_le_of_orderOf_eq_two {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hp3 : 3 ≤ p) (hℓ3 : 3 ≤ ℓ) (h : orderOf (p : ZMod ℓ) = 2) : 2 * ℓ - 1 ≤ p := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h1 : (p : ZMod ℓ) ^ 2 = 1 := h ▸ pow_orderOf_eq_one _
  have h2 : (p : ZMod ℓ) ≠ 1 := by
    intro h2
    rw [h2, orderOf_one] at h
    omega
  have h4 : (p : ZMod ℓ) = -1 := (mul_self_eq_one_iff.mp (by rw [← sq, h1])).resolve_left h2
  have h5 : ℓ ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h4]
    ring
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hℓo : ℓ % 2 = 1 := hℓ.eq_two_or_odd.resolve_left (by omega)
  have h6 : 2 * ℓ ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes Nat.prime_two hℓ).mpr (by omega)) (by omega) h5
  have := Nat.le_of_dvd (by omega) h6
  omega

/-- Every other competing pair has a strictly smaller value. Unconditional. -/
theorem thresholdVal_lt_of_ne_two_mul_sub_one {q p ℓ : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime) (h : IsThresholdPair q p ℓ)
    (hne : ¬ (p = 2 * q - 1 ∧ ℓ = q)) :
    thresholdVal p (orderOf (p : ZMod ℓ)) ℓ < thresholdVal (2 * q - 1) 2 q := by
  have hcases : q = 3 ∨ q = 5 ∨ 7 ≤ q := by
    have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by norm_num)
    have h6 : q ≠ 6 := by rintro rfl; exact absurd hq (by norm_num)
    omega
  rcases hcases with rfl | rfl | h7
  · have h1 : thresholdVal (2 * 3 - 1) 2 3 = 271 / 3647 := thresholdVal_five_two_three
    rw [h1]
    exact thresholdVal_lt_of_ne_five_three h hne
  · exact absurd hp0 (by norm_num)
  obtain ⟨hp, hℓ, hqp, hqℓ, -, hd⟩ := h
  rcases hd.eq_or_lt with hd | hd
  · rw [← hd]
    have hle := two_mul_sub_one_le_of_orderOf_eq_two hp hℓ (by omega) (by omega) hd.symm
    have h1 : thresholdVal p 2 ℓ ≤ thresholdVal (2 * q - 1) 2 ℓ ∧
        (2 * q - 1 < p → thresholdVal p 2 ℓ < thresholdVal (2 * q - 1) 2 ℓ) := by
      rcases (show 2 * q - 1 ≤ p by omega).eq_or_lt with h | h
      · exact ⟨by rw [h], fun h' => absurd h' (by omega)⟩
      · have := thresholdVal_two_lt_left (ℓ := ℓ) (by omega) h (by omega)
        exact ⟨this.le, fun _ => this⟩
    rcases hqℓ.eq_or_lt with h | h
    · subst h
      exact h1.2 (by omega)
    · exact h1.1.trans_lt (thresholdVal_two_lt_right (by omega) h3 h)
  · exact (thresholdVal_lt_of_three_le h7 hqp hqℓ hd).trans
      (one_div_lt_thresholdVal_two_mul_sub_one h3)

/-- **The threshold when `2q - 1` is prime.** The largest value over the competing
pairs at `q` is that of the pair `(2q - 1, q)`. Unconditional. -/
theorem isThresholdMax_two_mul_sub_one {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime) :
    IsThresholdMax q (thresholdVal (2 * q - 1) 2 q) := by
  obtain ⟨hpair, hord⟩ := isThresholdPair_two_mul_sub_one hq h3 hp0
  refine ⟨⟨2 * q - 1, q, hpair, by rw [hord]⟩, fun p ℓ h => ?_⟩
  by_cases hne : p = 2 * q - 1 ∧ ℓ = q
  · obtain ⟨rfl, rfl⟩ := hne
    rw [hord]
  · exact (thresholdVal_lt_of_ne_two_mul_sub_one hq h3 hp0 h hne).le

/-- **The explicit theorem when `2q - 1` is prime.** Let `q` be an odd prime with
`2q - 1` prime. A solvable group of odd order with smallest prime divisor `q` which
is not supersolvable has `ψ′(G) ≤ ψ′(C_{2q-1}² ⋊ C_q)`, with equality exactly for
the groups `(C_{2q-1}² ⋊ C_q) × C_m` with `gcd(m, q(2q - 1)) = 1`. Solvability is a
hypothesis, as in `supersolvable_threshold`. -/
theorem supersolvable_threshold_two_mul_sub_one {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hp0 : (2 * q - 1).Prime)
    (G : Type u) [Group G] [Fintype G] (hsol : Group.IsSolvable G)
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ thresholdVal (2 * q - 1) 2 q ∧
      (psiRatio G = thresholdVal (2 * q - 1) 2 q ↔ IsThresholdGroup (2 * q - 1) q G) := by
  obtain ⟨hpair, hord⟩ := isThresholdPair_two_mul_sub_one hq h3 hp0
  obtain ⟨hle, hiff⟩ := supersolvable_threshold hq
    (isThresholdMax_two_mul_sub_one hq h3 hp0) G hsol hodd hmin hns
  refine ⟨hle, hiff.trans ⟨?_, fun h => ⟨2 * q - 1, q, hpair, by rw [hord], h⟩⟩⟩
  rintro ⟨p, ℓ, hpair', hval, hG⟩
  by_cases hne : p = 2 * q - 1 ∧ ℓ = q
  · obtain ⟨rfl, rfl⟩ := hne
    exact hG
  · exact absurd hval (thresholdVal_lt_of_ne_two_mul_sub_one hq h3 hp0 hpair' hne).ne

end PsiQ2
