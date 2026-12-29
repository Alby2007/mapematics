import PsiQ2.General.GcdOrderSum
import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic

/-!
# The supersolvability threshold: definitions and arithmetic (GT Brief 17)

`thresholdVal p d ℓ` is the value `ψ′(C_p^d ⋊ C_ℓ)` for a faithful action, and
`IsThresholdMax q c` says that `c` is the largest of these values over the
competing pairs of primes `p, ℓ ≥ q`, where `d` is the order of `p` modulo `ℓ`
and `d ≥ 2`.  This file contains the arithmetic of M5, M6 and M8, including the
existence of the maximum.  Unconditional.
-/

namespace PsiQ2

/-- The value `ψ′(C_p^d ⋊ C_ℓ)`. -/
def thresholdVal (p d ℓ : ℕ) : ℚ :=
  ((p : ℚ) ^ d + ((p : ℚ) ^ d - 1) * (p - 1) / ((ℓ : ℚ) ^ 2 - ℓ + 1)) *
    (p + 1) / ((p : ℚ) ^ (2 * d + 1) + 1)

/-- The pairs of primes that compete for the threshold at `q`. -/
def IsThresholdPair (q p ℓ : ℕ) : Prop :=
  p.Prime ∧ ℓ.Prime ∧ q ≤ p ∧ q ≤ ℓ ∧ p ≠ ℓ ∧ 2 ≤ orderOf (p : ZMod ℓ)

/-- `c` is the largest value over all competing pairs. -/
def IsThresholdMax (q : ℕ) (c : ℚ) : Prop :=
  (∃ p ℓ, IsThresholdPair q p ℓ ∧ thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c) ∧
    ∀ p ℓ, IsThresholdPair q p ℓ → thresholdVal p (orderOf (p : ZMod ℓ)) ℓ ≤ c

/-- The drop factor `1 / (ℓ² - ℓ + 1)` lies in `(0, 1/7]` for `ℓ ≥ 3`. -/
lemma drop_pos_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    0 < 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) ∧ 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) ≤ 1 / 7 := by
  have h : (3 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  have h7 : (7 : ℚ) ≤ (ℓ : ℚ) ^ 2 - ℓ + 1 := by nlinarith
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h7⟩

lemma thresholdVal_eq (p d ℓ : ℕ) :
    thresholdVal p d ℓ = ((p : ℚ) ^ d + ((p : ℚ) ^ d - 1) * (p - 1) * (1 / ((ℓ : ℚ) ^ 2 - ℓ + 1))) *
      (p + 1) / ((p : ℚ) ^ (2 * d + 1) + 1) := by
  rw [thresholdVal, mul_one_div]

/-- **M6, the case `a = k` is best.** The bound `T(a)` of the brief, with
`a = b + k`, is at most its value at `a = k`, strictly if `b ≠ 0`. -/
theorem truncated_ratio_le {p k b ℓ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) :
    ((gcdSum (p ^ (b + k)) (p ^ b) : ℚ) + 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) *
        ((gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b))) /
      psiC (p ^ (b + k)) ≤ thresholdVal p k ℓ ∧
    (b ≠ 0 → ((gcdSum (p ^ (b + k)) (p ^ b) : ℚ) + 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) *
        ((gcdSum (p ^ (b + k)) (p ^ (b + 1)) : ℚ) - gcdSum (p ^ (b + k)) (p ^ b))) /
      psiC (p ^ (b + k)) < thresholdVal p k ℓ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hz0, hz7⟩ := drop_pos_le hℓ
  rw [gcdSum_succ_sub hp, gcdSum_prime_pow hp, psiC_prime_pow_eq_div hp, psiC_prime_pow_eq_div hp,
    thresholdVal_eq]
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)
  have hx3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  set x : ℚ := (p : ℚ)
  have hP : x ^ 2 ≤ x ^ (j + 1) := pow_le_pow_right₀ (by linarith) hk
  set P : ℚ := x ^ (j + 1) with hPdef
  have hu : 1 ≤ x ^ b := one_le_pow₀ (by linarith)
  set u : ℚ := x ^ b with hudef
  have hP9 : 9 ≤ P := by nlinarith
  -- both sides have the form `(α U + 1) / (β U + 1)` with `U = u²` and `U = 1`
  set α : ℚ := x + (P - 1) * (x + 1) * (1 + z * (x - 1)) with hα
  set β : ℚ := P ^ 2 * x with hβ
  have hαβ : α < β := by
    have h1 : (x + 1) * (1 + z * (x - 1)) ≤ x ^ 2 := by nlinarith
    have h2 : (P - 1) * ((x + 1) * (1 + z * (x - 1))) ≤ (P - 1) * P :=
      mul_le_mul_of_nonneg_left (h1.trans hP) (by linarith)
    have h3 : x ≤ P := by nlinarith
    nlinarith
  have hβ0 : 0 < β := by positivity
  have hL : ((x ^ (2 * b + 1) + 1) / (x + 1) + (x ^ (b + (j + 1)) - u) * u +
      z * ((x ^ (b + (j + 1)) - u) * (x ^ (b + 1) - u))) /
        ((x ^ (2 * (b + (j + 1)) + 1) + 1) / (x + 1)) = (α * u ^ 2 + 1) / (β * u ^ 2 + 1) := by
    have e1 : x ^ (b + (j + 1)) = u * P := pow_add _ _ _
    have e2 : x ^ (2 * b + 1) = u ^ 2 * x := by rw [hudef]; ring
    have e3 : x ^ (2 * (b + (j + 1)) + 1) = β * u ^ 2 := by rw [hβ, hudef, hPdef]; ring
    have e4 : x ^ (b + 1) = u * x := pow_succ _ _
    rw [e1, e2, e3, e4]
    have h1 : x + 1 ≠ 0 := by positivity
    have h2 : β * u ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    rw [hα]
    ring
  have hR : (P + (P - 1) * (x - 1) * z) * (x + 1) / (x ^ (2 * (j + 1) + 1) + 1) =
      (α + 1) / (β + 1) := by
    have e3 : x ^ (2 * (j + 1) + 1) = β := by rw [hβ, hPdef]; ring
    rw [e3, hα]
    congr 1
    ring
  rw [hL, hR]
  have hU : 1 ≤ u ^ 2 := one_le_pow₀ hu
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hαβ.le)]
  · intro hb
    have hu' : 1 < u := one_lt_pow₀ (by linarith) hb
    have hU' : 1 < u ^ 2 := one_lt_pow₀ hu' (by norm_num)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hU') (sub_pos.mpr hαβ)]

/-- **M6, the case `k = d` is best**, one step. -/
lemma thresholdVal_succ_lt {p k ℓ : ℕ} (hp3 : 3 ≤ p) (hk : 1 ≤ k) (hℓ : 3 ≤ ℓ) :
    thresholdVal p (k + 1) ℓ < thresholdVal p k ℓ := by
  obtain ⟨hz0, hz7⟩ := drop_pos_le hℓ
  rw [thresholdVal_eq, thresholdVal_eq]
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)
  have hx3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  set x : ℚ := (p : ℚ)
  have hP : x ≤ x ^ k := le_self_pow₀ (by linarith) (by omega)
  have e1 : x ^ (k + 1) = x ^ k * x := pow_succ _ _
  have e2 : x ^ (2 * (k + 1) + 1) = (x ^ k) ^ 2 * x * x ^ 2 := by ring
  have e3 : x ^ (2 * k + 1) = (x ^ k) ^ 2 * x := by ring
  rw [e1, e2, e3]
  set P : ℚ := x ^ k
  set D : ℚ := P ^ 2 * x with hD
  set B : ℚ := P + (P - 1) * (x - 1) * z with hB
  have hBP : P ≤ B := by
    have : 0 ≤ (P - 1) * (x - 1) * z :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hz0.le
    linarith
  have hD1 : 27 ≤ D := by
    have : 9 ≤ P ^ 2 := by nlinarith
    nlinarith
  have h1 : P * x + (P * x - 1) * (x - 1) * z ≤ (x + 1) * B := by
    have h2 : 0 ≤ (x - 1) * z * (P - x) :=
      mul_nonneg (mul_nonneg (by linarith) hz0.le) (by linarith)
    rw [hB]
    linarith
  have hB0 : 0 < B := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : (x + 1) * (D + 1) < D * x ^ 2 + 1 := by
    have h4 : x ≤ x ^ 2 - x - 1 := by nlinarith
    have h5 : D * x ≤ D * (x ^ 2 - x - 1) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 : 27 * x ≤ D * x := mul_le_mul_of_nonneg_right hD1 (by linarith)
    linarith
  calc (P * x + (P * x - 1) * (x - 1) * z) * (x + 1) * (D + 1)
      ≤ (x + 1) * B * (x + 1) * (D + 1) := by gcongr
    _ = B * (x + 1) * ((x + 1) * (D + 1)) := by ring
    _ < B * (x + 1) * (D * x ^ 2 + 1) := by gcongr

/-- **M6, the case `k = d` is best.** -/
lemma thresholdVal_le_of_le {p d k ℓ : ℕ} (hp3 : 3 ≤ p) (hd : 1 ≤ d) (hℓ : 3 ≤ ℓ) (h : d ≤ k) :
    thresholdVal p k ℓ ≤ thresholdVal p d ℓ ∧ (d < k → thresholdVal p k ℓ < thresholdVal p d ℓ) := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  | succ k hk ih =>
    have h1 := (thresholdVal_succ_lt hp3 (hd.trans hk) hℓ).trans_le ih.1
    exact ⟨h1.le, fun _ => h1⟩

/-- The lower bound `1 / p ^ d` for the value of a pair, used in M5. -/
lemma one_div_pow_lt_thresholdVal {p d ℓ : ℕ} (hp3 : 3 ≤ p) (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d) :
    1 / (p : ℚ) ^ d < thresholdVal p d ℓ := by
  obtain ⟨hz0, -⟩ := drop_pos_le hℓ
  rw [thresholdVal_eq]
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)
  have hx3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  set x : ℚ := (p : ℚ)
  have hP : x ≤ x ^ d := le_self_pow₀ (by linarith) (by omega)
  have e3 : x ^ (2 * d + 1) = (x ^ d) ^ 2 * x := by ring
  rw [e3]
  set P : ℚ := x ^ d
  have h0 : 0 ≤ (P - 1) * (x - 1) * z :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hz0.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : P * (x + 1) * P ≤ (P + (P - 1) * (x - 1) * z) * (x + 1) * P := by
    have : P ≤ P + (P - 1) * (x - 1) * z := by linarith
    gcongr
  nlinarith

/-- The upper bound of M8 and M9 for the value of a pair. -/
lemma thresholdVal_le {p d ℓ : ℕ} (hp3 : 3 ≤ p) (hℓ : 3 ≤ ℓ) :
    thresholdVal p d ℓ ≤ (1 + (p - 1) * (1 / ((ℓ : ℚ) ^ 2 - ℓ + 1))) * (p + 1) /
      (p : ℚ) ^ (d + 1) := by
  obtain ⟨hz0, -⟩ := drop_pos_le hℓ
  rw [thresholdVal_eq]
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)
  have hx3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  set x : ℚ := (p : ℚ)
  have hP : 1 ≤ x ^ d := one_le_pow₀ (by linarith)
  have e3 : x ^ (2 * d + 1) = x ^ d * (x ^ d * x) := by ring
  rw [e3, pow_succ x d]
  set P : ℚ := x ^ d
  have h0 : 0 ≤ (x - 1) * z := mul_nonneg (by linarith) hz0.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : P + (P - 1) * (x - 1) * z ≤ P * (1 + (x - 1) * z) := by nlinarith
  calc (P + (P - 1) * (x - 1) * z) * (x + 1) * (P * x)
      ≤ P * (1 + (x - 1) * z) * (x + 1) * (P * x) := by gcongr
    _ = (1 + (x - 1) * z) * (x + 1) * (P * (P * x)) := by ring
    _ ≤ (1 + (x - 1) * z) * (x + 1) * (P * (P * x) + 1) := by
        have : 0 ≤ (1 + (x - 1) * z) * (x + 1) := by positivity
        nlinarith

/-- The crude upper bound of M8. -/
lemma thresholdVal_le_two_div {p d ℓ : ℕ} (hp3 : 3 ≤ p) (hℓ : 3 ≤ ℓ) :
    thresholdVal p (d + 1) ℓ ≤ 2 / (p : ℚ) ^ d := by
  obtain ⟨hz0, hz7⟩ := drop_pos_le hℓ
  refine (thresholdVal_le hp3 hℓ).trans ?_
  set z : ℚ := 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1)
  have hx3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  set x : ℚ := (p : ℚ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + (x - 1) * z) * (x + 1) ≤ 2 * x ^ 2 := by nlinarith
  calc (1 + (x - 1) * z) * (x + 1) * x ^ d ≤ 2 * x ^ 2 * x ^ d := by gcongr
    _ = 2 * x ^ (d + 1 + 1) := by ring

/-- **M5, the competing pair for `q ≥ 5`.** There is a competing pair `(q, ℓ)`
for which the order of `q` modulo `ℓ` is at most `q - 2`. -/
theorem exists_isThresholdPair_of_five_le {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    ∃ ℓ, IsThresholdPair q q ℓ ∧ orderOf (q : ZMod ℓ) ≤ q - 2 := by
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨d, hd, hd1, hd2⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
  have hd3 : d ≤ q - 2 := by
    rcases Nat.lt_or_ge d (q - 1) with h | h
    · omega
    · exfalso
      have he : d = 2 * ((q - 1) / 2) := by omega
      rcases hd.eq_one_or_self_of_dvd 2 ⟨_, he⟩ with h | h <;> omega
  set S := ∑ i ∈ Finset.range d, q ^ i with hS
  have hgeom : S * (q - 1) + 1 = q ^ d := by
    have := Nat.geomSum_eq hq.two_le d
    have h2 := Nat.sub_one_dvd_pow_sub_one q d
    rw [hS, this, Nat.div_mul_cancel h2, Nat.sub_add_cancel (Nat.one_le_pow _ _ hq.pos)]
  have hS1 : S ≠ 1 := by
    intro h
    rw [h, one_mul, Nat.sub_add_cancel hq.one_lt.le] at hgeom
    have := Nat.pow_right_injective hq.two_le (hgeom.symm.trans (pow_one q).symm)
    exact hd.one_lt.ne' this
  set ℓ := S.minFac with hℓ
  have hℓp : ℓ.Prime := Nat.minFac_prime hS1
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓS : ℓ ∣ S := Nat.minFac_dvd S
  have hpow : (q : ZMod ℓ) ^ d = 1 := by
    have h1 : ((S * (q - 1) + 1 : ℕ) : ZMod ℓ) = ((q ^ d : ℕ) : ZMod ℓ) := by rw [hgeom]
    push_cast at h1
    rw [show ((S : ℕ) : ZMod ℓ) = 0 from (ZMod.natCast_eq_zero_iff S ℓ).mpr hℓS, zero_mul,
      zero_add] at h1
    exact h1.symm
  have hne : (q : ZMod ℓ) ≠ 1 := by
    intro h1
    -- then `ℓ ∣ d`, so `ℓ = d` and `d ∣ q - 1`, impossible by size
    have h2 : ((S : ℕ) : ZMod ℓ) = (d : ZMod ℓ) := by
      rw [hS]
      push_cast
      rw [h1]
      simp
    rw [show ((S : ℕ) : ZMod ℓ) = 0 from (ZMod.natCast_eq_zero_iff S ℓ).mpr hℓS] at h2
    have h3 : ℓ ∣ d := (ZMod.natCast_eq_zero_iff d ℓ).mp h2.symm
    have h4 : ℓ = d := (Nat.prime_dvd_prime_iff_eq hℓp hd).mp h3
    have h5 : ℓ ∣ q - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pred hq.pos, h1, sub_self]
    rw [h4] at h5
    obtain ⟨m, hm⟩ := h5
    have hm1 : m ≠ 0 := by rintro rfl; omega
    have hm2 : m ≠ 1 := by rintro rfl; omega
    have : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega)
    omega
  have : Fact d.Prime := ⟨hd⟩
  have hord : orderOf (q : ZMod ℓ) = d := orderOf_eq_prime hpow hne
  have hq0 : (q : ZMod ℓ) ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne_zero] at hpow
    exact zero_ne_one hpow
  have hdvd : d ∣ ℓ - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq0)
  have hℓodd : ℓ % 2 = 1 := by
    refine hℓp.eq_two_or_odd.resolve_left fun h2 => ?_
    have h3 := Nat.le_of_dvd (by have := hℓp.two_le; omega) hdvd
    omega
  have hℓq : q < ℓ := by
    have hd2 : d % 2 = 1 := hd.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have h3 := hℓp.two_le
    have hm0 : m ≠ 0 := by rintro rfl; omega
    have hm1 : m ≠ 1 := by rintro rfl; omega
    have : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega)
    omega
  exact ⟨ℓ, ⟨hq, hℓp, le_rfl, hℓq.le, hℓq.ne, by rw [hord]; exact hd.two_le⟩, by rw [hord]; exact hd3⟩

/-- The pair `(5, 3)` competes for `q = 3`. -/
lemma isThresholdPair_five_three : IsThresholdPair 3 5 3 ∧ orderOf ((5 : ℕ) : ZMod 3) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : orderOf ((5 : ℕ) : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  exact ⟨⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, h.ge⟩, h⟩

lemma thresholdVal_five_two_three : thresholdVal 5 2 3 = 271 / 3647 := by
  norm_num [thresholdVal]

/-- **M8, existence.** The largest value over the competing pairs exists. -/
theorem exists_isThresholdMax {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) :
    ∃ c, IsThresholdMax q c := by
  classical
  obtain ⟨p₀, ℓ₀, h₀⟩ : ∃ p ℓ, IsThresholdPair q p ℓ := by
    rcases Nat.lt_or_ge q 5 with h | h
    · have : q = 3 := by
        rcases (by omega : q = 3 ∨ q = 4) with h | h
        · exact h
        · subst h; exact absurd hq (by norm_num)
      subst this
      exact ⟨5, 3, isThresholdPair_five_three.1⟩
    · obtain ⟨ℓ, h, -⟩ := exists_isThresholdPair_of_five_le hq h
      exact ⟨q, ℓ, h⟩
  let val : ℕ × ℕ → ℚ := fun x => thresholdVal x.1 (orderOf (x.1 : ZMod x.2)) x.2
  have hv0 : 0 < val (p₀, ℓ₀) := lt_trans (by
    have : (0 : ℚ) < p₀ := by exact_mod_cast h₀.1.pos
    positivity) (one_div_pow_lt_thresholdVal (h3.trans h₀.2.2.1) (h3.trans h₀.2.2.2.1)
      (one_le_two.trans h₀.2.2.2.2.2))
  obtain ⟨B, hB⟩ := exists_nat_gt (2 / val (p₀, ℓ₀))
  -- pairs with at least this value are bounded
  have hbound : ∀ p ℓ, IsThresholdPair q p ℓ → val (p₀, ℓ₀) ≤ val (p, ℓ) →
      p < B + 1 ∧ ℓ < B ^ (B + 1) + 1 := by
    intro p ℓ h hle
    obtain ⟨hp, hℓ, hqp, hqℓ, hne, hd⟩ := h
    have : Fact ℓ.Prime := ⟨hℓ⟩
    set d := orderOf (p : ZMod ℓ) with hdef
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hp0 : (0 : ℚ) < (p : ℚ) ^ e := by
      have : (0 : ℚ) < p := by exact_mod_cast hp.pos
      positivity
    have h1 : val (p₀, ℓ₀) ≤ 2 / (p : ℚ) ^ e := by
      refine hle.trans ?_
      change thresholdVal p d ℓ ≤ _
      rw [he]
      exact thresholdVal_le_two_div (h3.trans hqp) (h3.trans hqℓ)
    have h2 : (p : ℚ) ^ e < B := by
      refine lt_of_le_of_lt ?_ hB
      rw [le_div_iff₀ hp0] at h1
      rw [le_div_iff₀ hv0]
      linarith
    have h2' : p ^ e < B := by exact_mod_cast h2
    have hpB : p ≤ B := (Nat.le_self_pow (by omega) p).trans h2'.le
    have heB : e < B := (Nat.lt_pow_self hp.one_lt).trans h2'
    refine ⟨by omega, ?_⟩
    have h5 : (p : ZMod ℓ) ^ d = 1 := pow_orderOf_eq_one _
    have h6 : ℓ ∣ p ^ d - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      rw [h5, sub_self]
    have h7 : 1 < p ^ d := Nat.one_lt_pow (by omega) hp.one_lt
    have h8 := Nat.le_of_dvd (by omega) h6
    have h9 : p ^ d ≤ B ^ (B + 1) :=
      (Nat.pow_le_pow_left hpB d).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  let S : Finset (ℕ × ℕ) := (Finset.range (B + 1) ×ˢ Finset.range (B ^ (B + 1) + 1)).filter
    fun x => IsThresholdPair q x.1 x.2
  have hmem : (p₀, ℓ₀) ∈ S := by
    obtain ⟨h1, h2⟩ := hbound p₀ ℓ₀ h₀ le_rfl
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h1, h2⟩, h₀⟩
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image val ⟨_, hmem⟩
  refine ⟨val x, ⟨x.1, x.2, (Finset.mem_filter.mp hx).2, rfl⟩, fun p ℓ h => ?_⟩
  by_cases hle : val (p₀, ℓ₀) ≤ val (p, ℓ)
  · obtain ⟨h1, h2⟩ := hbound p ℓ h hle
    refine hmax (p, ℓ) ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h1, h2⟩, h⟩
  · exact (not_le.mp hle).le.trans (hmax _ hmem)

end PsiQ2
