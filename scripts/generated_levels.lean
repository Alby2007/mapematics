
/-- The full weighted harmonic bound including the `d = 1` term:
`W_j(y) = Σ_{1 ≤ d ≤ y} (1/d)(log(y/d))^j ≤ (log y)^{j+1}/(j+1) + (log y)^j`. -/
theorem weightedHarmonic_le (j : ℕ) (y : ℕ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 y, (1 / (d : ℝ)) * (Real.log ((y : ℝ) / d)) ^ j ≤
      (Real.log y) ^ (j + 1) / (j + 1) + (Real.log y) ^ j := by
  have hsplit : Finset.Icc 1 y = insert 1 (Finset.Icc 2 y) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : 1 ∉ Finset.Icc 2 y := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have hd1 : (1 / ((1 : ℕ) : ℝ)) * (Real.log ((y : ℝ) / ((1 : ℕ) : ℝ))) ^ j = (Real.log y) ^ j := by
    simp
  have htail := weighted_log_telescope j y hy
  linarith [hd1, htail]

/-- Monotonicity of `u * (log u)^i` on `[1, ∞)`. -/
theorem mul_pow_log_mono (i : ℕ) {u₀ u₁ : ℝ} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * (Real.log u₀) ^ i ≤ u₁ * (Real.log u₁) ^ i := by
  have hl0 : 0 ≤ Real.log u₀ := Real.log_nonneg h1
  have h10 : (0 : ℝ) < u₀ := by linarith
  have hl1 : Real.log u₀ ≤ Real.log u₁ := Real.log_le_log h10 h
  have hp : (Real.log u₀) ^ i ≤ (Real.log u₁) ^ i := pow_le_pow_left₀ hl0 hl1 i
  exact mul_le_mul h hp (pow_nonneg hl0 i) (by linarith)

/-- Monotonicity of `c * u * (log u)^i` for nonnegative `c`. -/
theorem scaled_mul_pow_log_mono (c : ℝ) (hc : 0 ≤ c) (i : ℕ) {u₀ u₁ : ℝ}
    (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    c * (u₀ * (Real.log u₀) ^ i) ≤ c * (u₁ * (Real.log u₁) ^ i) :=
  mul_le_mul_of_nonneg_left (mul_pow_log_mono i h1 h) hc

/-- Monotonicity of `u * Q2(log u)` on `[1, ∞)`, termwise. -/
theorem transport_two {u₀ u₁ : ℝ} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * ((1 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) ≤ u₁ * ((1 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) := by
  have m1 := scaled_mul_pow_log_mono (1 : ℝ) (by norm_num) 1 h1 h
  have m0 := scaled_mul_pow_log_mono (1 : ℝ) (by norm_num) 0 h1 h
  have e0 : u₀ * ((1 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) = (1 : ℝ) * (u₀ * ((Real.log u₀))^1) + (1 : ℝ) * (u₀ * ((Real.log u₀))^0) := by ring
  have e1 : u₁ * ((1 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) = (1 : ℝ) * (u₁ * ((Real.log u₁))^1) + (1 : ℝ) * (u₁ * ((Real.log u₁))^0) := by ring
  rw [e0, e1]
  linarith [m1, m0]

/-- Monotonicity of `u * Q3(log u)` on `[1, ∞)`, termwise. -/
theorem transport_three {u₀ u₁ : ℝ} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * (((1 : ℝ)/2) * ((Real.log u₀))^2 + (2 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) ≤ u₁ * (((1 : ℝ)/2) * ((Real.log u₁))^2 + (2 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) := by
  have m2 := scaled_mul_pow_log_mono ((1 : ℝ)/2) (by norm_num) 2 h1 h
  have m1 := scaled_mul_pow_log_mono (2 : ℝ) (by norm_num) 1 h1 h
  have m0 := scaled_mul_pow_log_mono (1 : ℝ) (by norm_num) 0 h1 h
  have e0 : u₀ * (((1 : ℝ)/2) * ((Real.log u₀))^2 + (2 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) = ((1 : ℝ)/2) * (u₀ * ((Real.log u₀))^2) + (2 : ℝ) * (u₀ * ((Real.log u₀))^1) + (1 : ℝ) * (u₀ * ((Real.log u₀))^0) := by ring
  have e1 : u₁ * (((1 : ℝ)/2) * ((Real.log u₁))^2 + (2 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) = ((1 : ℝ)/2) * (u₁ * ((Real.log u₁))^2) + (2 : ℝ) * (u₁ * ((Real.log u₁))^1) + (1 : ℝ) * (u₁ * ((Real.log u₁))^0) := by ring
  rw [e0, e1]
  linarith [m2, m1, m0]

/-- Monotonicity of `u * Q4(log u)` on `[1, ∞)`, termwise. -/
theorem transport_four {u₀ u₁ : ℝ} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * (((1 : ℝ)/6) * ((Real.log u₀))^3 + ((3 : ℝ)/2) * ((Real.log u₀))^2 + (3 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) ≤ u₁ * (((1 : ℝ)/6) * ((Real.log u₁))^3 + ((3 : ℝ)/2) * ((Real.log u₁))^2 + (3 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) := by
  have m3 := scaled_mul_pow_log_mono ((1 : ℝ)/6) (by norm_num) 3 h1 h
  have m2 := scaled_mul_pow_log_mono ((3 : ℝ)/2) (by norm_num) 2 h1 h
  have m1 := scaled_mul_pow_log_mono (3 : ℝ) (by norm_num) 1 h1 h
  have m0 := scaled_mul_pow_log_mono (1 : ℝ) (by norm_num) 0 h1 h
  have e0 : u₀ * (((1 : ℝ)/6) * ((Real.log u₀))^3 + ((3 : ℝ)/2) * ((Real.log u₀))^2 + (3 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) = ((1 : ℝ)/6) * (u₀ * ((Real.log u₀))^3) + ((3 : ℝ)/2) * (u₀ * ((Real.log u₀))^2) + (3 : ℝ) * (u₀ * ((Real.log u₀))^1) + (1 : ℝ) * (u₀ * ((Real.log u₀))^0) := by ring
  have e1 : u₁ * (((1 : ℝ)/6) * ((Real.log u₁))^3 + ((3 : ℝ)/2) * ((Real.log u₁))^2 + (3 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) = ((1 : ℝ)/6) * (u₁ * ((Real.log u₁))^3) + ((3 : ℝ)/2) * (u₁ * ((Real.log u₁))^2) + (3 : ℝ) * (u₁ * ((Real.log u₁))^1) + (1 : ℝ) * (u₁ * ((Real.log u₁))^0) := by ring
  rw [e0, e1]
  linarith [m3, m2, m1, m0]

/-- Monotonicity of `u * Q5(log u)` on `[1, ∞)`, termwise. -/
theorem transport_five {u₀ u₁ : ℝ} (h1 : 1 ≤ u₀) (h : u₀ ≤ u₁) :
    u₀ * (((1 : ℝ)/24) * ((Real.log u₀))^4 + ((2 : ℝ)/3) * ((Real.log u₀))^3 + (3 : ℝ) * ((Real.log u₀))^2 + (4 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) ≤ u₁ * (((1 : ℝ)/24) * ((Real.log u₁))^4 + ((2 : ℝ)/3) * ((Real.log u₁))^3 + (3 : ℝ) * ((Real.log u₁))^2 + (4 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) := by
  have m4 := scaled_mul_pow_log_mono ((1 : ℝ)/24) (by norm_num) 4 h1 h
  have m3 := scaled_mul_pow_log_mono ((2 : ℝ)/3) (by norm_num) 3 h1 h
  have m2 := scaled_mul_pow_log_mono (3 : ℝ) (by norm_num) 2 h1 h
  have m1 := scaled_mul_pow_log_mono (4 : ℝ) (by norm_num) 1 h1 h
  have m0 := scaled_mul_pow_log_mono (1 : ℝ) (by norm_num) 0 h1 h
  have e0 : u₀ * (((1 : ℝ)/24) * ((Real.log u₀))^4 + ((2 : ℝ)/3) * ((Real.log u₀))^3 + (3 : ℝ) * ((Real.log u₀))^2 + (4 : ℝ) * ((Real.log u₀))^1 + (1 : ℝ) * ((Real.log u₀))^0) = ((1 : ℝ)/24) * (u₀ * ((Real.log u₀))^4) + ((2 : ℝ)/3) * (u₀ * ((Real.log u₀))^3) + (3 : ℝ) * (u₀ * ((Real.log u₀))^2) + (4 : ℝ) * (u₀ * ((Real.log u₀))^1) + (1 : ℝ) * (u₀ * ((Real.log u₀))^0) := by ring
  have e1 : u₁ * (((1 : ℝ)/24) * ((Real.log u₁))^4 + ((2 : ℝ)/3) * ((Real.log u₁))^3 + (3 : ℝ) * ((Real.log u₁))^2 + (4 : ℝ) * ((Real.log u₁))^1 + (1 : ℝ) * ((Real.log u₁))^0) = ((1 : ℝ)/24) * (u₁ * ((Real.log u₁))^4) + ((2 : ℝ)/3) * (u₁ * ((Real.log u₁))^3) + (3 : ℝ) * (u₁ * ((Real.log u₁))^2) + (4 : ℝ) * (u₁ * ((Real.log u₁))^1) + (1 : ℝ) * (u₁ * ((Real.log u₁))^0) := by ring
  rw [e0, e1]
  linarith [m4, m3, m2, m1, m0]

/-- Refined cardinality bound for length-2 tuples. -/
theorem card_two_refined (y : ℕ) (hy : 1 ≤ y) :
    ((positiveMulTupleLE 2 y).card : ℝ) ≤ (y : ℝ) * ((1 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  have hrec := card_positiveMulTupleLE_succ_le_sum 1 y
  have hcast : ((positiveMulTupleLE 2 y).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 1 (y / m)).card : ℝ) := by
    have h1 : ((positiveMulTupleLE 2 y).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE 1 (y / m)).card : ℕ) : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE 1 (y / m)).card : ℝ) ≤ (y : ℝ) / m := by
    intro m hm
    have hcard1 := card_positiveMulTupleLE_one_le (y / m)
    have hcast1 : ((positiveMulTupleLE 1 (y / m)).card : ℝ) ≤ ((y / m : ℕ) : ℝ) := by
      exact_mod_cast hcard1
    exact hcast1.trans Nat.cast_div_le
  have hsum := Finset.sum_le_sum hterm
  have hexpand : ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m) =
      (y : ℝ) * ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)) := by
    have pw : ∀ m ∈ Finset.Icc (1:ℕ) y, ((y:ℝ)/m) =
        (y : ℝ) * ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl pw, ← Finset.mul_sum]
    congr 1
    calc ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))
      _ = (1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0) := by rw [← mul_sum]
  have hW0 := weightedHarmonic_le 0 y hy
  have hynonneg : (0 : ℝ) ≤ y := by positivity
  have hcombined : (y : ℝ) * ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)) ≤ (y : ℝ) * ((1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := by
    apply mul_le_mul_of_nonneg_left _ hynonneg
    have s0 := mul_le_mul_of_nonneg_left hW0 (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
    linarith [s0]
  have hfinal : (y : ℝ) * ((1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) = (y : ℝ) * ((1 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by ring
  calc ((positiveMulTupleLE 2 y).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 1 (y / m)).card : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m) := hsum
    _ = (y : ℝ) * ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)) := hexpand
    _ ≤ (y : ℝ) * ((1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := hcombined
    _ = (y : ℝ) * ((1 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := hfinal

/-- Refined cardinality bound for length-3 tuples. -/
theorem card_three_refined (y : ℕ) (hy : 1 ≤ y) :
    ((positiveMulTupleLE 3 y).card : ℝ) ≤ (y : ℝ) * (((1 : ℝ)/2) * ((Real.log y))^2 + (2 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  have hrec := card_positiveMulTupleLE_succ_le_sum 2 y
  have hcast : ((positiveMulTupleLE 3 y).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 2 (y / m)).card : ℝ) := by
    have h1 : ((positiveMulTupleLE 3 y).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE 2 (y / m)).card : ℕ) : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE 2 (y / m)).card : ℝ) ≤ (y : ℝ) / m * ((1 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    have hd1 : 1 ≤ y / m := (Nat.one_le_div_iff (by omega : 0 < m)).mpr hmy
    have hu1 : (1 : ℝ) ≤ ((y / m : ℕ) : ℝ) := by exact_mod_cast hd1
    have hule : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := Nat.cast_div_le
    have hk := card_two_refined (y / m) hd1
    calc ((positiveMulTupleLE 2 (y / m)).card : ℝ)
        ≤ ((y / m : ℕ) : ℝ) * ((1 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^1 + (1 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^0) := hk
      _ ≤ (y : ℝ) / m * ((1 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := transport_two hu1 hule
  have hsum := Finset.sum_le_sum hterm
  have hexpand : ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * ((1 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
      (y : ℝ) * ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) := by
    have pw : ∀ m ∈ Finset.Icc (1:ℕ) y, ((y:ℝ)/m * ((1 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
        (y : ℝ) * ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl pw, ← Finset.mul_sum]
    congr 1
    calc ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, (1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) +
        ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)) :=
        Finset.sum_add_distrib
      _ = (1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)) := by rw [← mul_sum, ← mul_sum]
  have hW1 := weightedHarmonic_le 1 y hy
  have hW0 := weightedHarmonic_le 0 y hy
  have hynonneg : (0 : ℝ) ≤ y := by positivity
  have hcombined : (y : ℝ) * ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) ≤ (y : ℝ) * ((1 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := by
    apply mul_le_mul_of_nonneg_left _ hynonneg
    have s1 := mul_le_mul_of_nonneg_left hW1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
    have s0 := mul_le_mul_of_nonneg_left hW0 (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
    linarith [s1, s0]
  have hfinal : (y : ℝ) * ((1 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) = (y : ℝ) * (((1 : ℝ)/2) * ((Real.log y))^2 + (2 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by ring
  calc ((positiveMulTupleLE 3 y).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 2 (y / m)).card : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * ((1 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) := hsum
    _ = (y : ℝ) * ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) := hexpand
    _ ≤ (y : ℝ) * ((1 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := hcombined
    _ = (y : ℝ) * (((1 : ℝ)/2) * ((Real.log y))^2 + (2 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := hfinal

/-- Refined cardinality bound for length-4 tuples. -/
theorem card_four_refined (y : ℕ) (hy : 1 ≤ y) :
    ((positiveMulTupleLE 4 y).card : ℝ) ≤ (y : ℝ) * (((1 : ℝ)/6) * ((Real.log y))^3 + ((3 : ℝ)/2) * ((Real.log y))^2 + (3 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  have hrec := card_positiveMulTupleLE_succ_le_sum 3 y
  have hcast : ((positiveMulTupleLE 4 y).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 3 (y / m)).card : ℝ) := by
    have h1 : ((positiveMulTupleLE 4 y).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE 3 (y / m)).card : ℕ) : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE 3 (y / m)).card : ℝ) ≤ (y : ℝ) / m * (((1 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (2 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    have hd1 : 1 ≤ y / m := (Nat.one_le_div_iff (by omega : 0 < m)).mpr hmy
    have hu1 : (1 : ℝ) ≤ ((y / m : ℕ) : ℝ) := by exact_mod_cast hd1
    have hule : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := Nat.cast_div_le
    have hk := card_three_refined (y / m) hd1
    calc ((positiveMulTupleLE 3 (y / m)).card : ℝ)
        ≤ ((y / m : ℕ) : ℝ) * (((1 : ℝ)/2) * ((Real.log ((y / m : ℕ) : ℝ)))^2 + (2 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^1 + (1 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^0) := hk
      _ ≤ (y : ℝ) / m * (((1 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (2 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := transport_three hu1 hule
  have hsum := Finset.sum_le_sum hterm
  have hexpand : ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * (((1 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (2 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
      (y : ℝ) * (((1 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((2 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) := by
    have pw : ∀ m ∈ Finset.Icc (1:ℕ) y, ((y:ℝ)/m * (((1 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (2 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
        (y : ℝ) * (((1 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((2 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl pw, ← Finset.mul_sum]
    congr 1
    calc ∑ m ∈ Finset.Icc (1:ℕ) y, (((1 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((2 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) +
        ∑ m ∈ Finset.Icc (1:ℕ) y, ((2 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) :=
        Finset.sum_add_distrib
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + (∑ m ∈ Finset.Icc (1:ℕ) y, (2 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) := by rw [Finset.sum_add_distrib]
      _ = ((1 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((2 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))) := by rw [← mul_sum, ← mul_sum, ← mul_sum]
  have hW2 := weightedHarmonic_le 2 y hy
  have hW1 := weightedHarmonic_le 1 y hy
  have hW0 := weightedHarmonic_le 0 y hy
  have hynonneg : (0 : ℝ) ≤ y := by positivity
  have hcombined : (y : ℝ) * (((1 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((2 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) ≤ (y : ℝ) * (((1 : ℝ)/2) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (2 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := by
    apply mul_le_mul_of_nonneg_left _ hynonneg
    have s2 := mul_le_mul_of_nonneg_left hW2 (by norm_num : (0 : ℝ) ≤ ((1 : ℝ)/2))
    have s1 := mul_le_mul_of_nonneg_left hW1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
    have s0 := mul_le_mul_of_nonneg_left hW0 (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
    linarith [s2, s1, s0]
  have hfinal : (y : ℝ) * (((1 : ℝ)/2) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (2 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) = (y : ℝ) * (((1 : ℝ)/6) * ((Real.log y))^3 + ((3 : ℝ)/2) * ((Real.log y))^2 + (3 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by ring
  calc ((positiveMulTupleLE 4 y).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 3 (y / m)).card : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * (((1 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (2 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) := hsum
    _ = (y : ℝ) * (((1 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((2 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) := hexpand
    _ ≤ (y : ℝ) * (((1 : ℝ)/2) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (2 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := hcombined
    _ = (y : ℝ) * (((1 : ℝ)/6) * ((Real.log y))^3 + ((3 : ℝ)/2) * ((Real.log y))^2 + (3 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := hfinal

/-- Refined cardinality bound for length-5 tuples. -/
theorem card_five_refined (y : ℕ) (hy : 1 ≤ y) :
    ((positiveMulTupleLE 5 y).card : ℝ) ≤ (y : ℝ) * (((1 : ℝ)/24) * ((Real.log y))^4 + ((2 : ℝ)/3) * ((Real.log y))^3 + (3 : ℝ) * ((Real.log y))^2 + (4 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  have hrec := card_positiveMulTupleLE_succ_le_sum 4 y
  have hcast : ((positiveMulTupleLE 5 y).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 4 (y / m)).card : ℝ) := by
    have h1 : ((positiveMulTupleLE 5 y).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE 4 (y / m)).card : ℕ) : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE 4 (y / m)).card : ℝ) ≤ (y : ℝ) / m * (((1 : ℝ)/6) * ((Real.log ((y:ℝ)/m)))^3 + ((3 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    have hd1 : 1 ≤ y / m := (Nat.one_le_div_iff (by omega : 0 < m)).mpr hmy
    have hu1 : (1 : ℝ) ≤ ((y / m : ℕ) : ℝ) := by exact_mod_cast hd1
    have hule : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := Nat.cast_div_le
    have hk := card_four_refined (y / m) hd1
    calc ((positiveMulTupleLE 4 (y / m)).card : ℝ)
        ≤ ((y / m : ℕ) : ℝ) * (((1 : ℝ)/6) * ((Real.log ((y / m : ℕ) : ℝ)))^3 + ((3 : ℝ)/2) * ((Real.log ((y / m : ℕ) : ℝ)))^2 + (3 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^1 + (1 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^0) := hk
      _ ≤ (y : ℝ) / m * (((1 : ℝ)/6) * ((Real.log ((y:ℝ)/m)))^3 + ((3 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := transport_four hu1 hule
  have hsum := Finset.sum_le_sum hterm
  have hexpand : ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * (((1 : ℝ)/6) * ((Real.log ((y:ℝ)/m)))^3 + ((3 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
      (y : ℝ) * (((1 : ℝ)/6) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (((3 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := by
    have pw : ∀ m ∈ Finset.Icc (1:ℕ) y, ((y:ℝ)/m * (((1 : ℝ)/6) * ((Real.log ((y:ℝ)/m)))^3 + ((3 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
        (y : ℝ) * (((1 : ℝ)/6) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (((3 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl pw, ← Finset.mul_sum]
    congr 1
    calc ∑ m ∈ Finset.Icc (1:ℕ) y, (((1 : ℝ)/6) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (((3 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))))
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/6) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) +
        ∑ m ∈ Finset.Icc (1:ℕ) y, (((3 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) :=
        Finset.sum_add_distrib
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/6) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (∑ m ∈ Finset.Icc (1:ℕ) y, ((3 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ∑ m ∈ Finset.Icc (1:ℕ) y, ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) := by rw [Finset.sum_add_distrib]
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/6) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (∑ m ∈ Finset.Icc (1:ℕ) y, ((3 : ℝ)/2) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + (∑ m ∈ Finset.Icc (1:ℕ) y, (3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) := by rw [Finset.sum_add_distrib]
      _ = ((1 : ℝ)/6) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (((3 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))) := by rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have hW3 := weightedHarmonic_le 3 y hy
  have hW2 := weightedHarmonic_le 2 y hy
  have hW1 := weightedHarmonic_le 1 y hy
  have hW0 := weightedHarmonic_le 0 y hy
  have hynonneg : (0 : ℝ) ≤ y := by positivity
  have hcombined : (y : ℝ) * (((1 : ℝ)/6) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (((3 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) ≤ (y : ℝ) * (((1 : ℝ)/6) * ((Real.log y)^(3+1)/(3+1) + (Real.log y)^3) + ((3 : ℝ)/2) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (3 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := by
    apply mul_le_mul_of_nonneg_left _ hynonneg
    have s3 := mul_le_mul_of_nonneg_left hW3 (by norm_num : (0 : ℝ) ≤ ((1 : ℝ)/6))
    have s2 := mul_le_mul_of_nonneg_left hW2 (by norm_num : (0 : ℝ) ≤ ((3 : ℝ)/2))
    have s1 := mul_le_mul_of_nonneg_left hW1 (by norm_num : (0 : ℝ) ≤ (3 : ℝ))
    have s0 := mul_le_mul_of_nonneg_left hW0 (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
    linarith [s3, s2, s1, s0]
  have hfinal : (y : ℝ) * (((1 : ℝ)/6) * ((Real.log y)^(3+1)/(3+1) + (Real.log y)^3) + ((3 : ℝ)/2) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (3 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) = (y : ℝ) * (((1 : ℝ)/24) * ((Real.log y))^4 + ((2 : ℝ)/3) * ((Real.log y))^3 + (3 : ℝ) * ((Real.log y))^2 + (4 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by ring
  calc ((positiveMulTupleLE 5 y).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 4 (y / m)).card : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * (((1 : ℝ)/6) * ((Real.log ((y:ℝ)/m)))^3 + ((3 : ℝ)/2) * ((Real.log ((y:ℝ)/m)))^2 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) := hsum
    _ = (y : ℝ) * (((1 : ℝ)/6) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (((3 : ℝ)/2) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := hexpand
    _ ≤ (y : ℝ) * (((1 : ℝ)/6) * ((Real.log y)^(3+1)/(3+1) + (Real.log y)^3) + ((3 : ℝ)/2) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (3 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := hcombined
    _ = (y : ℝ) * (((1 : ℝ)/24) * ((Real.log y))^4 + ((2 : ℝ)/3) * ((Real.log y))^3 + (3 : ℝ) * ((Real.log y))^2 + (4 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := hfinal

/-- Refined cardinality bound for length-6 tuples. -/
theorem card_six_refined (y : ℕ) (hy : 1 ≤ y) :
    ((positiveMulTupleLE 6 y).card : ℝ) ≤ (y : ℝ) * (((1 : ℝ)/120) * ((Real.log y))^5 + ((5 : ℝ)/24) * ((Real.log y))^4 + ((5 : ℝ)/3) * ((Real.log y))^3 + (5 : ℝ) * ((Real.log y))^2 + (5 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  have hrec := card_positiveMulTupleLE_succ_le_sum 5 y
  have hcast : ((positiveMulTupleLE 6 y).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 5 (y / m)).card : ℝ) := by
    have h1 : ((positiveMulTupleLE 6 y).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE 5 (y / m)).card : ℕ) : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ m ∈ Finset.Icc 1 y,
      ((positiveMulTupleLE 5 (y / m)).card : ℝ) ≤ (y : ℝ) / m * (((1 : ℝ)/24) * ((Real.log ((y:ℝ)/m)))^4 + ((2 : ℝ)/3) * ((Real.log ((y:ℝ)/m)))^3 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^2 + (4 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    have hd1 : 1 ≤ y / m := (Nat.one_le_div_iff (by omega : 0 < m)).mpr hmy
    have hu1 : (1 : ℝ) ≤ ((y / m : ℕ) : ℝ) := by exact_mod_cast hd1
    have hule : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := Nat.cast_div_le
    have hk := card_five_refined (y / m) hd1
    calc ((positiveMulTupleLE 5 (y / m)).card : ℝ)
        ≤ ((y / m : ℕ) : ℝ) * (((1 : ℝ)/24) * ((Real.log ((y / m : ℕ) : ℝ)))^4 + ((2 : ℝ)/3) * ((Real.log ((y / m : ℕ) : ℝ)))^3 + (3 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^2 + (4 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^1 + (1 : ℝ) * ((Real.log ((y / m : ℕ) : ℝ)))^0) := hk
      _ ≤ (y : ℝ) / m * (((1 : ℝ)/24) * ((Real.log ((y:ℝ)/m)))^4 + ((2 : ℝ)/3) * ((Real.log ((y:ℝ)/m)))^3 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^2 + (4 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0) := transport_five hu1 hule
  have hsum := Finset.sum_le_sum hterm
  have hexpand : ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * (((1 : ℝ)/24) * ((Real.log ((y:ℝ)/m)))^4 + ((2 : ℝ)/3) * ((Real.log ((y:ℝ)/m)))^3 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^2 + (4 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
      (y : ℝ) * (((1 : ℝ)/24) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (((2 : ℝ)/3) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))))) := by
    have pw : ∀ m ∈ Finset.Icc (1:ℕ) y, ((y:ℝ)/m * (((1 : ℝ)/24) * ((Real.log ((y:ℝ)/m)))^4 + ((2 : ℝ)/3) * ((Real.log ((y:ℝ)/m)))^3 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^2 + (4 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) =
        (y : ℝ) * (((1 : ℝ)/24) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (((2 : ℝ)/3) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))))) := by
      intro m hm
      ring
    rw [Finset.sum_congr rfl pw, ← Finset.mul_sum]
    congr 1
    calc ∑ m ∈ Finset.Icc (1:ℕ) y, (((1 : ℝ)/24) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (((2 : ℝ)/3) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))))
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/24) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) +
        ∑ m ∈ Finset.Icc (1:ℕ) y, (((2 : ℝ)/3) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) :=
        Finset.sum_add_distrib
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/24) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (∑ m ∈ Finset.Icc (1:ℕ) y, ((2 : ℝ)/3) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ∑ m ∈ Finset.Icc (1:ℕ) y, ((3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := by rw [Finset.sum_add_distrib]
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/24) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (∑ m ∈ Finset.Icc (1:ℕ) y, ((2 : ℝ)/3) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (∑ m ∈ Finset.Icc (1:ℕ) y, (3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ∑ m ∈ Finset.Icc (1:ℕ) y, ((4 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := by rw [Finset.sum_add_distrib]
      _ = ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ)/24) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (∑ m ∈ Finset.Icc (1:ℕ) y, ((2 : ℝ)/3) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + (∑ m ∈ Finset.Icc (1:ℕ) y, (3 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + (∑ m ∈ Finset.Icc (1:ℕ) y, (4 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ∑ m ∈ Finset.Icc (1:ℕ) y, ((1 : ℝ) * ((1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := by rw [Finset.sum_add_distrib]
      _ = ((1 : ℝ)/24) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (((2 : ℝ)/3) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0))))) := by rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have hW4 := weightedHarmonic_le 4 y hy
  have hW3 := weightedHarmonic_le 3 y hy
  have hW2 := weightedHarmonic_le 2 y hy
  have hW1 := weightedHarmonic_le 1 y hy
  have hW0 := weightedHarmonic_le 0 y hy
  have hynonneg : (0 : ℝ) ≤ y := by positivity
  have hcombined : (y : ℝ) * (((1 : ℝ)/24) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (((2 : ℝ)/3) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))))) ≤ (y : ℝ) * (((1 : ℝ)/24) * ((Real.log y)^(4+1)/(4+1) + (Real.log y)^4) + ((2 : ℝ)/3) * ((Real.log y)^(3+1)/(3+1) + (Real.log y)^3) + (3 : ℝ) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (4 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := by
    apply mul_le_mul_of_nonneg_left _ hynonneg
    have s4 := mul_le_mul_of_nonneg_left hW4 (by norm_num : (0 : ℝ) ≤ ((1 : ℝ)/24))
    have s3 := mul_le_mul_of_nonneg_left hW3 (by norm_num : (0 : ℝ) ≤ ((2 : ℝ)/3))
    have s2 := mul_le_mul_of_nonneg_left hW2 (by norm_num : (0 : ℝ) ≤ (3 : ℝ))
    have s1 := mul_le_mul_of_nonneg_left hW1 (by norm_num : (0 : ℝ) ≤ (4 : ℝ))
    have s0 := mul_le_mul_of_nonneg_left hW0 (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
    linarith [s4, s3, s2, s1, s0]
  have hfinal : (y : ℝ) * (((1 : ℝ)/24) * ((Real.log y)^(4+1)/(4+1) + (Real.log y)^4) + ((2 : ℝ)/3) * ((Real.log y)^(3+1)/(3+1) + (Real.log y)^3) + (3 : ℝ) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (4 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) = (y : ℝ) * (((1 : ℝ)/120) * ((Real.log y))^5 + ((5 : ℝ)/24) * ((Real.log y))^4 + ((5 : ℝ)/3) * ((Real.log y))^3 + (5 : ℝ) * ((Real.log y))^2 + (5 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by ring
  calc ((positiveMulTupleLE 6 y).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 y, ((positiveMulTupleLE 5 (y / m)).card : ℝ) := hcast
    _ ≤ ∑ m ∈ Finset.Icc 1 y, ((y:ℝ)/m * (((1 : ℝ)/24) * ((Real.log ((y:ℝ)/m)))^4 + ((2 : ℝ)/3) * ((Real.log ((y:ℝ)/m)))^3 + (3 : ℝ) * ((Real.log ((y:ℝ)/m)))^2 + (4 : ℝ) * ((Real.log ((y:ℝ)/m)))^1 + (1 : ℝ) * ((Real.log ((y:ℝ)/m)))^0)) := hsum
    _ = (y : ℝ) * (((1 : ℝ)/24) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^4) + (((2 : ℝ)/3) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^3) + ((3 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^2) + ((4 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^1) + ((1 : ℝ) * (∑ m ∈ Finset.Icc (1:ℕ) y, (1/(m:ℝ)) * (Real.log ((y:ℝ)/m))^0)))))) := hexpand
    _ ≤ (y : ℝ) * (((1 : ℝ)/24) * ((Real.log y)^(4+1)/(4+1) + (Real.log y)^4) + ((2 : ℝ)/3) * ((Real.log y)^(3+1)/(3+1) + (Real.log y)^3) + (3 : ℝ) * ((Real.log y)^(2+1)/(2+1) + (Real.log y)^2) + (4 : ℝ) * ((Real.log y)^(1+1)/(1+1) + (Real.log y)^1) + (1 : ℝ) * ((Real.log y)^(0+1)/(0+1) + (Real.log y)^0)) := hcombined
    _ = (y : ℝ) * (((1 : ℝ)/120) * ((Real.log y))^5 + ((5 : ℝ)/24) * ((Real.log y))^4 + ((5 : ℝ)/3) * ((Real.log y))^3 + (5 : ℝ) * ((Real.log y))^2 + (5 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := hfinal

/-- Summatory ordered-factorization estimate at six factors, with the
refined polynomial leading coefficient 1/120. -/
theorem sum_tauSix_le_refined (y : ℕ) (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Icc 1 y, (tauSix n : ℝ)) ≤ (y : ℝ) * (((1 : ℝ)/120) * ((Real.log y))^5 + ((5 : ℝ)/24) * ((Real.log y))^4 + ((5 : ℝ)/3) * ((Real.log y))^3 + (5 : ℝ) * ((Real.log y))^2 + (5 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  have hsumnat := sum_orderedFactorizationCount_eq_card_positiveMulTupleLE 6 y
  have hsumtau :
      (∑ n ∈ Finset.Icc 1 y, tauSix n) = (positiveMulTupleLE 6 y).card := by
    calc
      (∑ n ∈ Finset.Icc 1 y, tauSix n) =
          ∑ n ∈ Finset.Icc 1 y, orderedFactorizationCount 6 n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            exact tauSix_eq_orderedFactorizationCount_six n
      _ = (positiveMulTupleLE 6 y).card := hsumnat
  have hsumreal : (∑ n ∈ Finset.Icc 1 y, (tauSix n : ℝ)) =
      ((positiveMulTupleLE 6 y).card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hsumtau
    simpa using hcast
  rw [hsumreal]
  exact card_six_refined y hy

/-- The refined polylogarithmic bound for the weighted squarefree divisor sum
with local factor six-to-the-omega, leading coefficient 1/120 restored. -/
theorem sum_squarefree_six_pow_primeFactors_card_le_refined
    (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ (Finset.Icc 1 y).filter Squarefree,
        (6 : ℝ) ^ d.primeFactors.card) ≤ (y : ℝ) * (((1 : ℝ)/120) * ((Real.log y))^5 + ((5 : ℝ)/24) * ((Real.log y))^4 + ((5 : ℝ)/3) * ((Real.log y))^3 + (5 : ℝ) * ((Real.log y))^2 + (5 : ℝ) * ((Real.log y))^1 + (1 : ℝ) * ((Real.log y))^0) := by
  classical
  let SF : Finset ℕ := (Finset.Icc 1 y).filter Squarefree
  have hrewrite :
      (∑ d ∈ SF, (6 : ℝ) ^ d.primeFactors.card) =
        ∑ d ∈ SF, (tauSix d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hnat := tauSix_eq_six_pow_primeFactors_card_of_squarefree hsq
    exact_mod_cast hnat.symm
  rw [hrewrite]
  have hsub : SF ⊆ Finset.Icc 1 y := by
    intro d hd
    exact (Finset.mem_filter.mp hd).1
  have hnonneg : ∀ d ∈ Finset.Icc 1 y, d ∉ SF → (0 : ℝ) ≤ tauSix d := by
    intro d hd1 hd2
    positivity
  have hextend :
      (∑ d ∈ SF, (tauSix d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 y, (tauSix d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  exact hextend.trans (sum_tauSix_le_refined y hy)

