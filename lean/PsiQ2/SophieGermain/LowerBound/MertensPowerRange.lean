import PsiQ2.SophieGermain.LowerBound.MertensTwoSided

/-!
# Mertens' second theorem, lower half, and prime sums over power ranges (Brief 74, WS2)

Unconditional and elementary.
- `sum_prime_reciprocal_Ioc_ge`: `Σ_{Y < p ⩽ N} 1/p ⩾ log log N − log log Y − 8/log Y`
  for `2 ⩽ Y ⩽ N`, by the same exact Abel summation as Brief 72's upper half
  `sum_prime_reciprocal_Ioc_le`, against the lower half of Mertens' first theorem.
- `primesRange a b`: the primes `q` with `a ⩽ q < b` (real endpoints), and the
  power-range sums `Σ_{x^a ⩽ q < x^b} 1/(q − 1) → log(b/a)` for fixed `0 < a < b`, as
  two explicit eventual bounds (`sum_primesRange_inv_pred_le`, `_ge`).
- `oddPrimesBelow z`, `V1 z = Π_{2 < q < z} (1 − 1/(q − 1))` (the [MS2017] `V₁` of the
  instance, p. 31), and `V1 (x^b)/V1 (x^a) → a/b` (`V1_ratio_tendsto`); in particular
  `V1 (x^{1/6})/V1 (x^{1/10}) → 3/5`.
-/

namespace PsiQ2

open Finset Filter Real

namespace MertensPowerRange

open MertensTwoSided

/-! ### Mertens' second theorem on an interval, lower half -/

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- The telescoping step of the lower half: for `i ⩾ 3`,
`log i·((log i)⁻¹ − (log (i + 1))⁻¹) ⩾ log log (i + 1) − log log i − 1/i²`. -/
theorem log_mul_diff_ge {i : ℕ} (hi : 3 ≤ i) :
    Real.log (Real.log ((i : ℝ) + 1)) - Real.log (Real.log i) - 1 / (i : ℝ) ^ 2 ≤
      Real.log i * ((Real.log i)⁻¹ - (Real.log ((i : ℝ) + 1))⁻¹) := by
  have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < i := by linarith
  set L₀ := Real.log i with hL₀
  set L₁ := Real.log ((i : ℝ) + 1) with hL₁
  have hL0 : 1 < L₀ := lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hi3)
  have hL01 : L₀ ≤ L₁ := Real.log_le_log hi0 (by linarith)
  have hL1 : 0 < L₁ := by linarith
  set d := L₁ - L₀ with hd
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 / i := by
    have h : d = Real.log (((i : ℝ) + 1) / i) := by
      rw [hd, hL₁, hL₀, Real.log_div (by linarith) hi0.ne']
    rw [h]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((i : ℝ) + 1) / i by positivity)
    have he : ((i : ℝ) + 1) / i - 1 = 1 / i := by field_simp; ring
    linarith
  -- log log (i+1) − log log i = log (L₁/L₀) ≤ L₁/L₀ − 1 = d/L₀
  have hll : Real.log L₁ - Real.log L₀ ≤ d / L₀ := by
    rw [← Real.log_div hL1.ne' (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L₁ / L₀ by positivity)
    have he : L₁ / L₀ - 1 = d / L₀ := by rw [hd]; field_simp
    linarith
  -- the right-hand side is d/L₁ = d/L₀ − d²/(L₀ L₁)
  have hrhs : L₀ * (L₀⁻¹ - L₁⁻¹) = d / L₀ - d ^ 2 / (L₀ * L₁) := by
    rw [hd]; field_simp; ring
  have hsq : d ^ 2 / (L₀ * L₁) ≤ 1 / (i : ℝ) ^ 2 := by
    have h1 : d ^ 2 ≤ (1 / (i : ℝ)) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
    have h2 : 1 ≤ L₀ * L₁ := by nlinarith
    calc d ^ 2 / (L₀ * L₁) ≤ d ^ 2 := div_le_self (by positivity) h2
      _ ≤ (1 / (i : ℝ)) ^ 2 := h1
      _ = 1 / (i : ℝ) ^ 2 := by rw [one_div_pow]
  rw [hrhs]
  linarith

/-- `Σ_{Y < i ⩽ N} 1/i² ⩽ 1/Y`. -/
theorem sum_inv_sq_Ioc_le (Y N : ℕ) (hY : 1 ≤ Y) :
    ∑ i ∈ Ioc Y N, 1 / (i : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
  rcases le_or_gt N Y with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have hIoc : Ioc Y N = Icc (Y + 1) N := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [hIoc]
  have hstep : ∀ i ∈ Icc (Y + 1) N, 1 / (i : ℝ) ^ 2 ≤
      (fun k : ℕ => (1 : ℝ) / ((k : ℝ) - 1)) i - (fun k : ℕ => (1 : ℝ) / ((k : ℝ) - 1)) (i + 1) := by
    intro i hi
    have hi2 : (2 : ℝ) ≤ i := by
      have := (mem_Icc.mp hi).1; exact_mod_cast (by omega : 2 ≤ i)
    simp only
    push_cast
    have h1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
    rw [show (i : ℝ) + 1 - 1 = i by ring, div_sub_div _ _ h1.ne' (by linarith : (i : ℝ) ≠ 0)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (sum_le_sum hstep).trans ?_
  rw [sum_Icc_forward_diff (Y + 1) (fun k : ℕ => (1 : ℝ) / ((k : ℝ) - 1)) (by omega)]
  push_cast
  have hN : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1 - 1) := by
    rw [show (N : ℝ) + 1 - 1 = N by ring]; positivity
  rw [show (Y : ℝ) + 1 - 1 = Y by ring]
  linarith

/-- **Mertens' second theorem on an interval, lower half.** For `2 ⩽ Y ⩽ N`,
`Σ_{Y < p ⩽ N} 1/p ⩾ log log N − log log Y − 8/log Y`. Unconditional: the exact Abel
summation of `sum_prime_reciprocal_Ioc_le`, with `Σ_{p ⩽ i} (log p)/p ⩾ log i − 3`
(`sum_primesLE_log_div_ge`) on the main sum and the telescope `log_mul_diff_ge`. -/
theorem sum_prime_reciprocal_Ioc_ge (Y N : ℕ) (hY : 2 ≤ Y) (hYN : Y ≤ N) :
    Real.log (Real.log N) - Real.log (Real.log Y) - 8 / Real.log Y ≤
      ∑ p ∈ (Ioc Y N).filter Nat.Prime, (1 : ℝ) / p := by
  let w : ℕ → ℝ := invLogN
  have hw : ∀ i, w i = (Real.log i)⁻¹ := fun i => rfl
  obtain ⟨k, rfl⟩ : ∃ k, N = Y + k := ⟨N - Y, by omega⟩
  have hlhs : ∑ p ∈ (Ioc Y (Y + k)).filter Nat.Prime, (1 : ℝ) / p =
      ∑ i ∈ Ioc Y (Y + k), (primeLogSum i - primeLogSum (i - 1)) * w i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : 2 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
    rw [primeLogSum_sub i (by omega)]
    have hlog : Real.log i ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < i))).ne'
    have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    split_ifs
    · rw [hw]; field_simp
    · simp
  rw [hlhs, abel_real]
  have hBup : ∀ i : ℕ, 1 ≤ i → primeLogSum i ≤ Real.log i + Real.log 4 :=
    fun i hi => sum_primesLE_log_div_le_log_add_log4 i hi
  have hBlo : ∀ i : ℕ, 1 ≤ i → Real.log i - 3 ≤ primeLogSum i :=
    fun i hi => sum_primesLE_log_div_ge i hi
  have hlogpos : ∀ i : ℕ, 2 ≤ i → 0 < Real.log i := fun i hi =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < i))
  have hdw : ∀ i : ℕ, 2 ≤ i → 0 ≤ w i - w (i + 1) := fun i hi => by
    have := inv_log_sub_inv_log_succ_nonneg hi
    rw [hw, show w (i + 1) = invLogN (i + 1) from rfl, invLogN_succ]; exact this
  -- the main sum
  have hmain : (Real.log (Real.log ((Y + k : ℕ) + 1 : ℕ)) - Real.log (Real.log (Y + 1 : ℕ))) -
        1 / (Y : ℝ) - 3 * (w (Y + 1) - w (Y + k + 1)) ≤
      ∑ i ∈ Ioc Y (Y + k), primeLogSum i * (w i - w (i + 1)) := by
    have hstep : ∀ i ∈ Ioc Y (Y + k),
        (Real.log (Real.log (i + 1 : ℕ)) - Real.log (Real.log i)) - 1 / (i : ℝ) ^ 2 -
          3 * (w i - w (i + 1)) ≤ primeLogSum i * (w i - w (i + 1)) := by
      intro i hi
      have hi3 : 3 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
      have h1 := mul_le_mul_of_nonneg_right (hBlo i (by omega)) (hdw i (by omega))
      have h2 := log_mul_diff_ge hi3
      rw [hw, show w (i + 1) = invLogN (i + 1) from rfl, invLogN_succ] at h1 ⊢
      push_cast
      rw [sub_mul] at h1
      linarith
    refine le_trans ?_ (Finset.sum_le_sum hstep)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htel1 : ∑ i ∈ Ioc Y (Y + k),
        (Real.log (Real.log (i + 1 : ℕ)) - Real.log (Real.log i)) =
          Real.log (Real.log ((Y + k : ℕ) + 1 : ℕ)) - Real.log (Real.log (Y + 1 : ℕ)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hIoc : Ioc Y (Y + k) = Icc (Y + 1) (Y + k) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc]
      have := sum_Icc_forward_diff (Y + 1) (fun i : ℕ => -Real.log (Real.log i)) (b := Y + k)
        (by omega)
      have h' : ∑ i ∈ Icc (Y + 1) (Y + k),
          (Real.log (Real.log (i + 1 : ℕ)) - Real.log (Real.log i)) =
          ∑ i ∈ Icc (Y + 1) (Y + k), (-Real.log (Real.log i) - -Real.log (Real.log (i + 1 : ℕ))) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h', this]
      ring
    have htel2 : ∑ i ∈ Ioc Y (Y + k), (w i - w (i + 1)) = w (Y + 1) - w (Y + k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hIoc : Ioc Y (Y + k) = Icc (Y + 1) (Y + k) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc, sum_Icc_forward_diff (Y + 1) w (by omega)]
    rw [htel1, htel2]
    have := sum_inv_sq_Ioc_le Y (Y + k) (by omega)
    linarith
  -- the boundary terms and the comparison with log log N − log log Y
  have hY0 : 0 < Real.log Y := hlogpos Y hY
  have hY1 : 0 < Real.log (Y + 1 : ℕ) := hlogpos (Y + 1) (by omega)
  have hN1 : 0 < Real.log (Y + k + 1 : ℕ) := hlogpos (Y + k + 1) (by omega)
  have hNpos : 0 < Real.log (Y + k : ℕ) := hlogpos (Y + k) (by omega)
  have hwY : w (Y + 1) = (Real.log (Y + 1 : ℕ))⁻¹ := hw _
  have hwN : w (Y + k + 1) = (Real.log (Y + k + 1 : ℕ))⁻¹ := hw _
  have hwY0 : 0 ≤ w (Y + 1) := by rw [hwY]; positivity
  have hwN0 : 0 ≤ w (Y + k + 1) := by rw [hwN]; positivity
  have hwYle : w (Y + 1) ≤ (Real.log Y)⁻¹ := by
    rw [hwY]
    exact inv_anti₀ hY0 (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y))
      (by exact_mod_cast (by omega : Y ≤ Y + 1)))
  have hwNle : w (Y + k + 1) ≤ w (Y + 1) := by
    rw [hwN, hwY]
    exact inv_anti₀ hY1 (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y + 1))
      (by exact_mod_cast (by omega : Y + 1 ≤ Y + k + 1)))
  -- −B(Y) w(Y+1) ≥ −1 − log 4·w(Y+1)
  have hb1 : -1 - Real.log 4 * w (Y + 1) ≤ -(primeLogSum Y * w (Y + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right (hBup Y (by omega)) hwY0
    have h2 : Real.log Y * w (Y + 1) ≤ 1 := by
      rw [hwY, ← div_eq_mul_inv, div_le_one hY1]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Y))
        (by exact_mod_cast (by omega : Y ≤ Y + 1))
    rw [add_mul] at h1
    linarith
  -- B(N) w(N+1) ≥ log N·w(N+1) − 3 w(N+1) ≥ 1 − w(N+1) − 3 w(N+1)
  have hb2 : 1 - 4 * w (Y + k + 1) ≤ primeLogSum (Y + k) * w (Y + k + 1) := by
    have h1 := mul_le_mul_of_nonneg_right (hBlo (Y + k) (by omega)) hwN0
    have h2 : 1 - w (Y + k + 1) ≤ Real.log (Y + k : ℕ) * w (Y + k + 1) := by
      rw [hwN]
      have hd : Real.log (Y + k + 1 : ℕ) - Real.log (Y + k : ℕ) ≤ 1 := by
        have hpos : (0 : ℝ) < (Y + k : ℕ) := by exact_mod_cast (by omega : 0 < Y + k)
        rw [← Real.log_div (by positivity) hpos.ne']
        have := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < ((Y + k + 1 : ℕ) : ℝ) / (Y + k : ℕ) by positivity)
        have he : ((Y + k + 1 : ℕ) : ℝ) / (Y + k : ℕ) - 1 = 1 / (Y + k : ℕ) := by
          push_cast; field_simp; ring
        have h1' : 1 / ((Y + k : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hpos]; exact_mod_cast (by omega : 1 ≤ Y + k)
        linarith
      have : Real.log (Y + k : ℕ) * (Real.log (Y + k + 1 : ℕ))⁻¹ =
          1 - (Real.log (Y + k + 1 : ℕ) - Real.log (Y + k : ℕ)) * (Real.log (Y + k + 1 : ℕ))⁻¹ := by
        field_simp; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hd (inv_pos.mpr hN1).le
      linarith
    rw [sub_mul] at h1
    linarith
  -- log log (N+1) ≥ log log N and log log (Y+1) ≤ log log Y + 1/log Y
  have hllN : Real.log (Real.log (Y + k : ℕ)) ≤ Real.log (Real.log ((Y + k : ℕ) + 1 : ℕ)) :=
    Real.log_le_log hNpos (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y + k))
      (by exact_mod_cast (by omega : Y + k ≤ Y + k + 1)))
  have hllY : Real.log (Real.log (Y + 1 : ℕ)) ≤ Real.log (Real.log Y) + (Real.log Y)⁻¹ := by
    have hY0' : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hd : Real.log (Y + 1 : ℕ) - Real.log Y ≤ 1 := by
      rw [← Real.log_div (by positivity) hY0'.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((Y + 1 : ℕ) : ℝ) / Y by positivity)
      have he : ((Y + 1 : ℕ) : ℝ) / Y - 1 = 1 / Y := by push_cast; field_simp; ring
      have h1Y : 1 / (Y : ℝ) ≤ 1 := by
        rw [div_le_one hY0']; exact_mod_cast (by omega : 1 ≤ Y)
      linarith
    rw [← sub_le_iff_le_add', ← Real.log_div hY1.ne' hY0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (Y + 1 : ℕ) / Real.log Y by
      positivity)
    have he : Real.log (Y + 1 : ℕ) / Real.log Y - 1 =
        (Real.log (Y + 1 : ℕ) - Real.log Y) * (Real.log Y)⁻¹ := by field_simp
    have := mul_le_mul_of_nonneg_right hd (inv_pos.mpr hY0).le
    linarith
  have hinvY : 1 / (Y : ℝ) ≤ (Real.log Y)⁻¹ := by
    have hY0' : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    rw [one_div]
    refine inv_anti₀ hY0 ?_
    have := Real.log_le_sub_one_of_pos hY0'
    linarith
  have hl4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith
  have hl40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h8 : 8 / Real.log Y = 8 * (Real.log Y)⁻¹ := by rw [div_eq_mul_inv]
  have hc1 : Real.log 4 * w (Y + 1) ≤ 2 * (Real.log Y)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hwYle hl40.le
    have h2 : Real.log 4 * (Real.log Y)⁻¹ ≤ 2 * (Real.log Y)⁻¹ :=
      mul_le_mul_of_nonneg_right hl4.le (inv_pos.mpr hY0).le
    linarith
  rw [h8]
  linarith [hmain, hb1, hb2, hllN, hllY, hinvY, hc1, hwYle, hwNle, hwN0]

/-! ### Prime sums over power ranges -/

/-- The primes `q` with `a ⩽ q < b`. -/
noncomputable def primesRange (a b : ℝ) : Finset ℕ :=
  (range ⌈b⌉₊).filter fun q => q.Prime ∧ a ≤ q

theorem mem_primesRange {a b : ℝ} {q : ℕ} :
    q ∈ primesRange a b ↔ q.Prime ∧ a ≤ q ∧ (q : ℝ) < b := by
  unfold primesRange
  rw [mem_filter, mem_range, Nat.lt_ceil]
  tauto

/-- For `a > 0`, `primesRange a b` is the primes of `(⌈a⌉ − 1, ⌈b⌉ − 1]`. -/
theorem primesRange_eq_Ioc {a b : ℝ} (ha : 0 < a) :
    primesRange a b = (Ioc (⌈a⌉₊ - 1) (⌈b⌉₊ - 1)).filter Nat.Prime := by
  ext q
  rw [mem_primesRange, mem_filter, mem_Ioc]
  have h1 : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ha).ne'
  constructor
  · rintro ⟨hq, haq, hqb⟩
    have h2 : ⌈a⌉₊ ≤ q := Nat.ceil_le.mpr haq
    have h3 : q < ⌈b⌉₊ := Nat.lt_ceil.mpr hqb
    exact ⟨⟨by omega, by omega⟩, hq⟩
  · rintro ⟨⟨h2, h3⟩, hq⟩
    exact ⟨hq, Nat.ceil_le.mp (by omega), Nat.lt_ceil.mp (by omega)⟩

theorem ceil_sub_one_ge {a : ℝ} (ha : 0 < a) : a - 1 ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ha).ne'
  rw [Nat.cast_sub h1, Nat.cast_one]
  linarith [Nat.le_ceil a]

theorem ceil_sub_one_lt {a : ℝ} (ha : 0 < a) : ((⌈a⌉₊ - 1 : ℕ) : ℝ) < a := by
  have h1 : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ha).ne'
  rw [Nat.cast_sub h1, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one ha.le]

/-- Upper bound over a real range: for `3 ⩽ A ⩽ B`,
`Σ_{A ⩽ q < B} 1/(q − 2) ⩽ log log B − log log (A − 1) + 6/log (A − 1) + 2/(A − 2)`. -/
theorem sum_primesRange_inv_sub_two_le_real {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ∑ q ∈ primesRange A B, (1 : ℝ) / ((q : ℝ) - 2) ≤
      Real.log (Real.log B) - Real.log (Real.log (A - 1)) + 6 / Real.log (A - 1) +
        2 / (A - 2) := by
  rw [primesRange_eq_Ioc (by linarith)]
  set Y := ⌈A⌉₊ - 1
  set N := ⌈B⌉₊ - 1
  have hY1 : A - 1 ≤ (Y : ℝ) := ceil_sub_one_ge (by linarith)
  have hN2 : (N : ℝ) < B := ceil_sub_one_lt (by linarith)
  have hY2 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hYN : Y ≤ N := by
    have : ⌈A⌉₊ ≤ ⌈B⌉₊ := Nat.ceil_mono hAB
    omega
  have h := MertensTwoSided.sum_prime_inv_sub_two_le Y N hY2 hYN
  have hlA : 0 < Real.log (A - 1) := Real.log_pos (by linarith)
  have hlY : Real.log (A - 1) ≤ Real.log Y := Real.log_le_log (by linarith) hY1
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast (hY2.trans hYN)
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have h1 : Real.log (Real.log N) ≤ Real.log (Real.log B) :=
    Real.log_le_log hlN (Real.log_le_log (by linarith) hN2.le)
  have h2 : Real.log (Real.log (A - 1)) ≤ Real.log (Real.log Y) := Real.log_le_log hlA hlY
  have h3 : 6 / Real.log Y ≤ 6 / Real.log (A - 1) := div_le_div_of_nonneg_left (by norm_num) hlA hlY
  have h4 : 2 / ((Y : ℝ) - 1) ≤ 2 / (A - 2) := div_le_div_of_nonneg_left (by norm_num)
    (by linarith) (by linarith)
  linarith

/-- Lower bound over a real range: for `3 ⩽ A ⩽ B`,
`Σ_{A ⩽ q < B} 1/q ⩾ log log (B − 1) − log log A − 8/log (A − 1)`. -/
theorem sum_primesRange_inv_ge_real {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log (B - 1)) - Real.log (Real.log A) - 8 / Real.log (A - 1) ≤
      ∑ q ∈ primesRange A B, (1 : ℝ) / q := by
  rw [primesRange_eq_Ioc (by linarith)]
  set Y := ⌈A⌉₊ - 1
  set N := ⌈B⌉₊ - 1
  have hY1 : A - 1 ≤ (Y : ℝ) := ceil_sub_one_ge (by linarith)
  have hY2' : (Y : ℝ) < A := ceil_sub_one_lt (by linarith)
  have hN1 : B - 1 ≤ (N : ℝ) := ceil_sub_one_ge (by linarith)
  have hY2 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hYN : Y ≤ N := by
    have : ⌈A⌉₊ ≤ ⌈B⌉₊ := Nat.ceil_mono hAB
    omega
  have h := sum_prime_reciprocal_Ioc_ge Y N hY2 hYN
  have hlA : 0 < Real.log (A - 1) := Real.log_pos (by linarith)
  have hlY : Real.log (A - 1) ≤ Real.log Y := Real.log_le_log (by linarith) hY1
  have hlY0 : 0 < Real.log Y := lt_of_lt_of_le hlA hlY
  have hlB : 0 < Real.log (B - 1) := Real.log_pos (by linarith)
  have h1 : Real.log (Real.log (B - 1)) ≤ Real.log (Real.log N) :=
    Real.log_le_log hlB (Real.log_le_log (by linarith) hN1)
  have h2 : Real.log (Real.log Y) ≤ Real.log (Real.log A) :=
    Real.log_le_log hlY0 (Real.log_le_log (by linarith) hY2'.le)
  have h3 : 8 / Real.log Y ≤ 8 / Real.log (A - 1) := div_le_div_of_nonneg_left (by norm_num) hlA hlY
  linarith

/-- `log (X − 1) ⩾ log X − log 2` for `X ⩾ 2`. -/
theorem log_sub_one_ge {X : ℝ} (hX : 2 ≤ X) : Real.log X - Real.log 2 ≤ Real.log (X - 1) := by
  rw [← Real.log_div (by linarith) (by norm_num)]
  exact Real.log_le_log (by linarith) (by linarith)

/-- The comparison `log β − log (α − c) ⩽ log (β/α) + c/(α − c)` for `0 < c < α`. -/
theorem log_sub_log_sub_le {α β c : ℝ} (hc : 0 < c) (hcα : c < α) (hβ : 0 < β) :
    Real.log β - Real.log (α - c) ≤ Real.log (β / α) + c / (α - c) := by
  have hα : 0 < α := by linarith
  have h1 : Real.log β - Real.log (α - c) = Real.log (β / α) + Real.log (α / (α - c)) := by
    rw [Real.log_div hβ.ne' hα.ne', Real.log_div hα.ne' (by linarith)]; ring
  rw [h1]
  have := Real.log_le_sub_one_of_pos (show 0 < α / (α - c) by
    exact div_pos hα (by linarith))
  have he : α / (α - c) - 1 = c / (α - c) := by field_simp; ring
  linarith

/-- The comparison `log (β − c) − log α ⩾ log (β/α) − c/(β − c)` for `0 < c < β`, `α > 0`. -/
theorem log_sub_sub_log_ge {α β c : ℝ} (hc : 0 < c) (hcβ : c < β) (hα : 0 < α) :
    Real.log (β / α) - c / (β - c) ≤ Real.log (β - c) - Real.log α := by
  have hβ : 0 < β := by linarith
  have h1 : Real.log (β - c) - Real.log α = Real.log (β / α) + Real.log ((β - c) / β) := by
    rw [Real.log_div hβ.ne' hα.ne', Real.log_div (by linarith) hβ.ne']; ring
  rw [h1]
  have := Real.log_le_sub_one_of_pos (show 0 < β / (β - c) by exact div_pos hβ (by linarith))
  have hinv : Real.log ((β - c) / β) = -Real.log (β / (β - c)) := by
    rw [← Real.log_inv, inv_div]
  have he : β / (β - c) - 1 = c / (β - c) := by field_simp; ring
  linarith

/-- Eventually `M ⩽ x^a` and `M ⩽ log x`, for `a > 0`. -/
theorem eventually_rpow_log_ge {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∀ᶠ x : ℕ in atTop, M ≤ (x : ℝ) ^ a ∧ M ≤ Real.log x := by
  have h1 : Tendsto (fun x : ℕ => (x : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (h1.eventually_ge_atTop M).and (h2.eventually_ge_atTop M)

/-- **The power-range sum, upper half.** For `0 < a ⩽ b` and `η > 0`, eventually
`Σ_{x^a ⩽ q < x^b} 1/(q − 2) ⩽ log (b/a) + η`. -/
theorem sum_primesRange_inv_sub_two_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∑ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), (1 : ℝ) / ((q : ℝ) - 2) ≤
      Real.log (b / a) + η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_rpow_log_ge ha (4 + 4 / η),
    eventually_rpow_log_ge ha ((Real.log 2 + 14 / η) / a), eventually_ge_atTop 1]
    with x hxa' hlx' hx1
  have hxa := hxa'.1
  have hlx := hlx'.2
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have h4η : 0 < 4 / η := by positivity
  set A := (x : ℝ) ^ a
  set B := (x : ℝ) ^ b
  set L := Real.log x
  have hA3 : 3 ≤ A := by linarith
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx1' hab
  have hlogA : Real.log A = a * L := Real.log_rpow hx0 a
  have hlogB : Real.log B = b * L := Real.log_rpow hx0 b
  have hmain := sum_primesRange_inv_sub_two_le_real hA3 hAB
  -- a L ≥ log 2 + 14/η
  have haL : Real.log 2 + 14 / η ≤ a * L := by
    rw [div_le_iff₀ ha] at hlx; linarith
  have hαc : 0 < a * L - Real.log 2 := by have : 0 < 14 / η := by positivity
                                          linarith
  have hlA1 : a * L - Real.log 2 ≤ Real.log (A - 1) := by
    have := log_sub_one_ge (show (2 : ℝ) ≤ A by linarith); linarith
  have hlA1pos : 0 < Real.log (A - 1) := lt_of_lt_of_le hαc hlA1
  have hbL : 0 < b * L := by nlinarith
  -- the log log difference
  have hll : Real.log (Real.log B) - Real.log (Real.log (A - 1)) ≤
      Real.log (b / a) + Real.log 2 / (a * L - Real.log 2) := by
    have h1 : Real.log (a * L - Real.log 2) ≤ Real.log (Real.log (A - 1)) :=
      Real.log_le_log hαc hlA1
    have h2 := log_sub_log_sub_le hl2 (by linarith : Real.log 2 < a * L) hbL
    have hba : b * L / (a * L) = b / a := by
      have : 0 < L := by nlinarith
      field_simp
    rw [hlogB]; rw [hba] at h2
    linarith
  have h6 : 6 / Real.log (A - 1) ≤ 6 / (a * L - Real.log 2) :=
    div_le_div_of_nonneg_left (by norm_num) hαc hlA1
  have hsmall : (Real.log 2 + 6) / (a * L - Real.log 2) ≤ η / 2 := by
    rw [div_le_iff₀ hαc]
    have : 14 / η * (η / 2) = 7 := by field_simp; norm_num
    nlinarith [Real.log_two_lt_d9]
  have h2A : 2 / (A - 2) ≤ η / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 / η * (η / 2) = 2 := by field_simp; norm_num
    nlinarith
  have hsplit : Real.log 2 / (a * L - Real.log 2) + 6 / (a * L - Real.log 2) =
      (Real.log 2 + 6) / (a * L - Real.log 2) := by rw [add_div]
  linarith

/-- **The power-range sum, lower half.** For `0 < a ⩽ b` and `η > 0`, eventually
`log (b/a) − η ⩽ Σ_{x^a ⩽ q < x^b} 1/q`. -/
theorem sum_primesRange_inv_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, Real.log (b / a) - η ≤
      ∑ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), (1 : ℝ) / q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_rpow_log_ge ha 4,
    eventually_rpow_log_ge ha ((Real.log 2 + 9 / η) / a), eventually_ge_atTop 1]
    with x hxa' hlx' hx1
  have hxa := hxa'.1
  have hlx := hlx'.2
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  set A := (x : ℝ) ^ a
  set B := (x : ℝ) ^ b
  set L := Real.log x
  have hA3 : 3 ≤ A := by linarith
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx1' hab
  have hlogA : Real.log A = a * L := Real.log_rpow hx0 a
  have hlogB : Real.log B = b * L := Real.log_rpow hx0 b
  have hmain := sum_primesRange_inv_ge_real hA3 hAB
  have haL : Real.log 2 + 9 / η ≤ a * L := by
    rw [div_le_iff₀ ha] at hlx; linarith
  have h9 : 0 < 9 / η := by positivity
  have hαc : 0 < a * L - Real.log 2 := by linarith
  have hL0 : 0 < L := by nlinarith
  have hbL : a * L ≤ b * L := mul_le_mul_of_nonneg_right hab hL0.le
  have hlA1 : a * L - Real.log 2 ≤ Real.log (A - 1) := by
    have := log_sub_one_ge (show (2 : ℝ) ≤ A by linarith); linarith
  have hlB1 : b * L - Real.log 2 ≤ Real.log (B - 1) := by
    have := log_sub_one_ge (show (2 : ℝ) ≤ B by linarith); linarith
  have hll : Real.log (b / a) - Real.log 2 / (a * L - Real.log 2) ≤
      Real.log (Real.log (B - 1)) - Real.log (Real.log A) := by
    have h1 : Real.log (b * L - Real.log 2) ≤ Real.log (Real.log (B - 1)) :=
      Real.log_le_log (by linarith) hlB1
    have h2 := log_sub_sub_log_ge hl2 (by linarith : Real.log 2 < b * L)
      (by positivity : 0 < a * L)
    have hba : b * L / (a * L) = b / a := by field_simp
    rw [hba] at h2
    have h3 : Real.log 2 / (b * L - Real.log 2) ≤ Real.log 2 / (a * L - Real.log 2) :=
      div_le_div_of_nonneg_left hl2.le hαc (by linarith)
    rw [hlogA]
    linarith
  have h8 : 8 / Real.log (A - 1) ≤ 8 / (a * L - Real.log 2) :=
    div_le_div_of_nonneg_left (by norm_num) hαc hlA1
  have hsmall : (Real.log 2 + 8) / (a * L - Real.log 2) ≤ η := by
    rw [div_le_iff₀ hαc]
    have : 9 / η * η = 9 := by field_simp
    nlinarith [Real.log_two_lt_d9]
  have hsplit : Real.log 2 / (a * L - Real.log 2) + 8 / (a * L - Real.log 2) =
      (Real.log 2 + 8) / (a * L - Real.log 2) := by rw [add_div]
  linarith

/-- For a prime `q ⩾ 3`: `1/q ⩽ 1/(q − 1) ⩽ 1/(q − 2)`. -/
theorem inv_le_inv_pred_le {q : ℕ} (hq : 3 ≤ q) :
    (1 : ℝ) / q ≤ 1 / ((q : ℝ) - 1) ∧ 1 / ((q : ℝ) - 1) ≤ 1 / ((q : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
    one_div_le_one_div_of_le (by linarith) (by linarith)⟩

/-- Every prime of `primesRange A B` with `A ⩾ 3` is at least `3`. -/
theorem three_le_of_mem_primesRange {A B : ℝ} (hA : 3 ≤ A) {q : ℕ} (hq : q ∈ primesRange A B) :
    3 ≤ q := by
  have := (mem_primesRange.mp hq).2.1
  have h : (3 : ℝ) ≤ q := hA.trans this
  exact_mod_cast h

/-- **`Σ_{x^a ⩽ q < x^b} 1/(q − 1) → log (b/a)`**, as two eventual bounds. -/
theorem sum_primesRange_inv_pred_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop,
      Real.log (b / a) - η ≤ ∑ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), (1 : ℝ) / ((q : ℝ) - 1) ∧
      ∑ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), (1 : ℝ) / ((q : ℝ) - 1) ≤
        Real.log (b / a) + η := by
  filter_upwards [sum_primesRange_inv_ge ha hab hη, sum_primesRange_inv_sub_two_le ha hab hη,
    eventually_rpow_log_ge ha 3] with x h1 h2 h3'
  have h3 := h3'.1
  have hq : ∀ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), 3 ≤ q :=
    fun q hq => three_le_of_mem_primesRange h3 hq
  constructor
  · exact h1.trans (sum_le_sum fun q hq' => (inv_le_inv_pred_le (hq q hq')).1)
  · exact (sum_le_sum fun q hq' => (inv_le_inv_pred_le (hq q hq')).2).trans h2

/-! ### `V₁` and its ratio over a power range -/

/-- The odd primes `q < z`. -/
noncomputable def oddPrimesBelow (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter fun q => q.Prime ∧ q ≠ 2

theorem mem_oddPrimesBelow {z : ℝ} {q : ℕ} :
    q ∈ oddPrimesBelow z ↔ q.Prime ∧ q ≠ 2 ∧ (q : ℝ) < z := by
  unfold oddPrimesBelow
  rw [mem_filter, mem_range, Nat.lt_ceil]
  tauto

/-- `V₁(z) = Π_{2 < q < z} (1 − 1/(q − 1))`, the [MS2017] `V₁` of the Chen instance
(p. 31: `g₁(p)/p = 1/(p − 1)` on odd `p`, `g₁(2) = 0`). -/
noncomputable def V1 (z : ℝ) : ℝ := ∏ q ∈ oddPrimesBelow z, (1 - 1 / ((q : ℝ) - 1))

theorem factor_pos {q : ℕ} (hq : 3 ≤ q) : 0 < 1 - 1 / ((q : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  rw [sub_pos, div_lt_one (by linarith)]; linarith

theorem three_le_of_mem_oddPrimesBelow {z : ℝ} {q : ℕ} (hq : q ∈ oddPrimesBelow z) : 3 ≤ q := by
  obtain ⟨hp, h2, -⟩ := mem_oddPrimesBelow.mp hq
  have := hp.two_le
  omega

theorem V1_pos (z : ℝ) : 0 < V1 z :=
  prod_pos fun _ hq => factor_pos (three_le_of_mem_oddPrimesBelow hq)

/-- For `3 ⩽ A ⩽ B`, the odd primes below `B` split as those below `A` and the primes
of `[A, B)`. -/
theorem oddPrimesBelow_eq_union {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    oddPrimesBelow B = oddPrimesBelow A ∪ primesRange A B := by
  ext q
  rw [mem_union, mem_oddPrimesBelow, mem_oddPrimesBelow, mem_primesRange]
  constructor
  · rintro ⟨hp, h2, hqB⟩
    rcases lt_or_ge (q : ℝ) A with h | h
    · exact Or.inl ⟨hp, h2, h⟩
    · exact Or.inr ⟨hp, h, hqB⟩
  · rintro (⟨hp, h2, hqA⟩ | ⟨hp, hAq, hqB⟩)
    · exact ⟨hp, h2, lt_of_lt_of_le hqA hAB⟩
    · refine ⟨hp, ?_, hqB⟩
      rintro rfl
      norm_num at hAq
      linarith

theorem disjoint_oddPrimesBelow_primesRange (A B : ℝ) :
    Disjoint (oddPrimesBelow A) (primesRange A B) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  exact absurd (mem_primesRange.mp h2).2.1 (not_le.mpr (mem_oddPrimesBelow.mp h1).2.2)

/-- `V₁(B) = V₁(A)·Π_{A ⩽ q < B} (1 − 1/(q − 1))` for `3 ⩽ A ⩽ B`. -/
theorem V1_eq_mul {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    V1 B = V1 A * ∏ q ∈ primesRange A B, (1 - 1 / ((q : ℝ) - 1)) := by
  unfold V1
  rw [oddPrimesBelow_eq_union hA hAB,
    prod_union (disjoint_oddPrimesBelow_primesRange A B)]

/-- Upper comparison: `Π (1 − 1/(q − 1)) ⩽ exp(−Σ 1/(q − 1))`. -/
theorem prod_factor_le_exp (R : Finset ℕ) (hR : ∀ q ∈ R, 3 ≤ q) :
    ∏ q ∈ R, (1 - 1 / ((q : ℝ) - 1)) ≤ Real.exp (-∑ q ∈ R, 1 / ((q : ℝ) - 1)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun q hq => (factor_pos (hR q hq)).le) (fun q hq => ?_)
  have := Real.add_one_le_exp (-(1 / ((q : ℝ) - 1)))
  linarith

/-- Lower comparison: `Π (1 − 1/(q − 1)) ⩾ exp(−Σ 1/(q − 2))`, since
`1 − 1/(q − 1) = 1/(1 + 1/(q − 2))`. -/
theorem exp_le_prod_factor (R : Finset ℕ) (hR : ∀ q ∈ R, 3 ≤ q) :
    Real.exp (-∑ q ∈ R, 1 / ((q : ℝ) - 2)) ≤ ∏ q ∈ R, (1 - 1 / ((q : ℝ) - 1)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun q hq => ?_)
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hR q hq
  set s := 1 / ((q : ℝ) - 2) with hs
  have hs0 : 0 < s := by rw [hs]; exact div_pos one_pos (by linarith)
  have h1 := Real.add_one_le_exp s
  have hfac : 1 - 1 / ((q : ℝ) - 1) = 1 / (1 + s) := by
    rw [eq_div_iff (by linarith), hs]
    have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
    have h1' : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hfac, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **The `V₁` ratio, explicit form.** For `0 < a ⩽ b` and `η > 0`, eventually
`(a/b)·e^{−η} ⩽ V₁(x^b)/V₁(x^a) ⩽ (a/b)·e^{η}`. -/
theorem V1_ratio_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop,
      a / b * Real.exp (-η) ≤ V1 ((x : ℝ) ^ b) / V1 ((x : ℝ) ^ a) ∧
      V1 ((x : ℝ) ^ b) / V1 ((x : ℝ) ^ a) ≤ a / b * Real.exp η := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  filter_upwards [sum_primesRange_inv_pred_bounds ha hab hη,
    sum_primesRange_inv_sub_two_le ha hab hη, eventually_rpow_log_ge ha 3,
    eventually_ge_atTop 1] with x h1 h2 h3' hx1
  have h3 := h3'.1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hAB : (x : ℝ) ^ a ≤ (x : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hx1' hab
  have hR : ∀ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), 3 ≤ q :=
    fun q hq => three_le_of_mem_primesRange h3 hq
  rw [V1_eq_mul h3 hAB, mul_div_cancel_left₀ _ (V1_pos _).ne']
  have hab' : Real.exp (-Real.log (b / a)) = a / b := by
    rw [Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div]
  constructor
  · refine le_trans ?_ (exp_le_prod_factor _ hR)
    calc a / b * Real.exp (-η) = Real.exp (-(Real.log (b / a) + η)) := by
          rw [neg_add, Real.exp_add, hab']
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · refine (prod_factor_le_exp _ hR).trans ?_
    calc Real.exp (-∑ q ∈ primesRange ((x : ℝ) ^ a) ((x : ℝ) ^ b), 1 / ((q : ℝ) - 1))
        ≤ Real.exp (-(Real.log (b / a) - η)) := Real.exp_le_exp.mpr (by linarith [h1.1])
      _ = a / b * Real.exp η := by rw [neg_sub, sub_eq_add_neg, Real.exp_add, hab', mul_comm]

/-- **`V₁(x^b)/V₁(x^a) → a/b`** for `0 < a ⩽ b`. Unconditional. -/
theorem V1_ratio_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℕ => V1 ((x : ℝ) ^ b) / V1 ((x : ℝ) ^ a)) atTop (nhds (a / b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < a / b := div_pos ha hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := Real.log (1 + ε / (2 * (a / b))) with hηdef
  have hη : 0 < η := Real.log_pos (by have : 0 < ε / (2 * (a / b)) := by positivity
                                      linarith)
  have hexp : Real.exp η = 1 + ε / (2 * (a / b)) := Real.exp_log (by positivity)
  filter_upwards [V1_ratio_bounds ha hab hη] with x ⟨hlo, hhi⟩
  rw [Real.dist_eq, abs_lt]
  have hup : a / b * Real.exp η = a / b + ε / 2 := by
    rw [hexp]; field_simp
  have hneg : 1 - Real.exp η ≤ Real.exp (-η) - 1 := by
    have hu : 0 < Real.exp η := Real.exp_pos η
    rw [Real.exp_neg, ← one_div, div_sub_one hu.ne', le_div_iff₀ hu]
    nlinarith [sq_nonneg (Real.exp η - 1)]
  have hlo' : a / b - ε / 2 ≤ a / b * Real.exp (-η) := by
    have := mul_le_mul_of_nonneg_left hneg hc.le
    nlinarith
  constructor <;> linarith

/-- The Chen pair: `V₁(x^{1/6})/V₁(x^{1/10}) → 3/5`. -/
theorem V1_ratio_tendsto_chen :
    Tendsto (fun x : ℕ => V1 ((x : ℝ) ^ ((1 : ℝ) / 6)) / V1 ((x : ℝ) ^ ((1 : ℝ) / 10))) atTop
      (nhds (3 / 5)) := by
  have := V1_ratio_tendsto (a := (1 : ℝ) / 10) (b := 1 / 6) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

end MertensPowerRange

end PsiQ2
