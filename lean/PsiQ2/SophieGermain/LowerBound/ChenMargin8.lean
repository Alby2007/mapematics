import PsiQ2.SophieGermain.LowerBound.ChenMarginGeneral

/-!
# Brief 97, WS2: Chen's constant comparison at sifting exponent `α = 1/8`

This file proves `1/200 ⩽ chenMarginGen (1/8) (3/10) (1/1000)` (`chenMargin8_ge`): Chen's
margin, in the general form of `ChenMarginGeneral.lean`, is positive at sifting level
`z = x^{1/8}`, switching level `y = x^{3/10}` and sieve level `x^{499/1000}`, the level the
project already has. The parameters satisfy `α + 3β = 41/40 > 1`, `β ⩽ 1/3` and
`α + β = 17/40 < 499/1000`.

The pieces, all at `θ = 499/1000`:
* `f₀(θ/α) = f₀(3.992) = log(2.992)/3.992`, on the branch `[2, 4]` of `f₀`
  (`sieveSmallF0_eight_ge`);
* on `t ∈ [1/8, 3/10]` the argument `8(θ − t)` lies in `[1.592, 2.992] ⊆ [1, 3]`, so
  `F₀ = 1/s` and the `S₂` integral has the closed form `log(4488/995)/3.992`
  (`chen8G_integral_eq`);
* the switched coefficient is `6·(1/8)·F₀(2.994) = (3/4)/2.994`;
* `δ₁(1/8, 3/10)` and `δ₂(3/10)` are bounded by upper step sums, 40 and 10 steps, with
  rational upper bounds for `log` (`chen8D1_integral_le`, `chen8D2_integral_le`).

The interval value (Brief 96's `margin_levels.py`, rigorous by interval computation) is
`≈ 0.0115`; the proved bound `1/200` leaves room for the step sums.

**Unconditional**, an inequality about explicit real functions. By itself it makes no
statement about primes: the endpoint at `x^{1/8}` also needs the pipeline re-run at these
parameters (notes §52.3). Nothing here is new: `z = x^{1/8}` is the sifting level of the
textbook expositions of Chen's theorem.
-/

namespace PsiQ2.ChenMargin8

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral

/-! ### The main term -/

theorem arg_main : (1 / 2 - 1 / 1000 : ℝ) / (1 / 8) = 499 / 125 := by norm_num

/-- `f₀(3.992) ⩾ 2·0.54797103/3.992`, on the branch `f₀(s) = log(s − 1)/s`. -/
theorem sieveSmallF0_eight_ge :
    2 * (54797103 / 100000000 : ℝ) / (499 / 125) ≤ sieveSmallF0 (499 / 125) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * (54797103 / 100000000 : ℝ) ≤ Real.log (499 / 125 - 1) := by
    rw [show (499 / 125 : ℝ) - 1 = 374 / 125 by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-! ### The `S₂` integral in closed form -/

/-- The `S₂` integrand at `α = 1/8`, `ε = 1/1000`. -/
noncomputable def chen8G (t : ℝ) : ℝ := sieveF0 ((1 / 2 - 1 / 1000 - t) / (1 / 8)) / t

/-- **The `S₂` integral**: `∫_{1/8}^{3/10} F₀(8(0.499 − t))/t dt = log(4488/995)/3.992`. -/
theorem chen8G_integral_eq :
    ∫ t in (1 / 8 : ℝ)..(3 / 10), chen8G t = Real.log (4488 / 995) / (499 / 125) := by
  have hcongr : EqOn chen8G (fun t => 1 / (t * (499 / 125 - 8 * t))) (uIcc (1 / 8) (3 / 10)) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    obtain ⟨h1, h2⟩ := ht
    simp only [chen8G]
    have e : (1 / 2 - 1 / 1000 - t) / (1 / 8 : ℝ) = 499 / 125 - 8 * t := by ring
    rw [e, sieveF0_of_le (by linarith)]
    have : 0 < 499 / 125 - 8 * t := by linarith
    have : 0 < t := by linarith
    field_simp
  rw [integral_congr hcongr]
  have key : ∀ x ∈ uIcc (1 / 8 : ℝ) (3 / 10), 0 < x ∧ 0 < 499 / 125 - 8 * x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log (x / (499 / 125 - 8 * x)) / (499 / 125))]
  · have e1 : Real.log ((3 / 10 : ℝ) / (499 / 125 - 8 * (3 / 10))) -
        Real.log ((1 / 8 : ℝ) / (499 / 125 - 8 * (1 / 8))) = Real.log (4488 / 995) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [← e1]
    ring
  · intro x hx
    obtain ⟨hx0, hx1⟩ := key x hx
    have h1 : HasDerivAt (fun x => x / (499 / 125 - 8 * x))
        ((1 * (499 / 125 - 8 * x) - x * (-(8 * 1))) / (499 / 125 - 8 * x) ^ 2) x := by
      have := (hasDerivAt_id' x).div (((hasDerivAt_id' x).const_mul 8).const_sub (499 / 125))
        hx1.ne'
      convert this using 1
    have h2 := (h1.log (div_pos hx0 hx1).ne').div_const (499 / 125)
    convert h2 using 1
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := key x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hx2 : x * (499 / 125 - 8 * x) ≠ 0 := by positivity
    exact continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub
      (continuousAt_const.mul continuousAt_id))) hx2

/-- `log(4488/995) ⩽ 37660493/25000000`. -/
theorem log_S2_le : Real.log (4488 / 995) ≤ (37660493 / 25000000 : ℝ) :=
  log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])

/-! ### `δ₁(1/8, 3/10)` -/

/-- The `δ₁` integrand at `β = 3/10`. -/
noncomputable def chen8D1 (α : ℝ) : ℝ := Real.log ((1 - α - 3 / 10) / (3 / 10)) / (α * (1 - α))

theorem chen8D1_continuousOn : ContinuousOn chen8D1 (Icc (1 / 8) (3 / 10)) := by
  unfold chen8D1
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.log ?_ ?_
    · exact ((continuous_const.sub continuous_id).sub continuous_const).div_const _ |>.continuousOn
    · intro α hα
      obtain ⟨_, h2⟩ := hα
      have ha : 0 < 1 - α - 3 / 10 := by linarith
      exact (div_pos ha (by norm_num)).ne'
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · intro α hα
    obtain ⟨h1, h2⟩ := hα
    have ha : 0 < α := by linarith
    have hb : 0 < 1 - α := by linarith
    exact (mul_pos ha hb).ne'

theorem chen8D1_intervalIntegrable {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3 / 10) : IntervalIntegrable chen8D1 volume a b :=
  (chen8D1_continuousOn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- On `[lo, hi] ⊆ [1/8, 3/10]` the `δ₁` integrand is at most `r/(lo(1 − lo))` once
`log((7/10 − lo)/(3/10)) ⩽ r`. -/
theorem chen8D1_le {lo hi α r : ℝ} (h1 : 1 / 8 ≤ lo) (h2 : hi ≤ 3 / 10)
    (hα : α ∈ Icc lo hi) (hr : Real.log ((7 / 10 - lo) / (3 / 10)) ≤ r) :
    chen8D1 α ≤ r / (lo * (1 - lo)) := by
  obtain ⟨hα1, hα2⟩ := hα
  have e : (1 - α - 3 / 10 : ℝ) = 7 / 10 - α := by ring
  have hl0 : 0 ≤ Real.log ((7 / 10 - α) / (3 / 10)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hl : Real.log ((7 / 10 - α) / (3 / 10)) ≤ r := by
    refine le_trans (Real.log_le_log (by apply div_pos <;> linarith) ?_) hr
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hlo : 0 < lo * (1 - lo) := mul_pos (by linarith) (by linarith)
  have hmul : lo * (1 - lo) ≤ α * (1 - α) := by nlinarith
  unfold chen8D1
  rw [e]
  calc Real.log ((7 / 10 - α) / (3 / 10)) / (α * (1 - α))
      ≤ r / (α * (1 - α)) := div_le_div_of_nonneg_right hl (by linarith)
    _ ≤ r / (lo * (1 - lo)) := div_le_div_of_nonneg_left (hl0.trans hl) hlo hmul

/-! ### `δ₂(3/10)` -/

/-- The `δ₂` integrand. -/
noncomputable def chen8D2 (α : ℝ) : ℝ := Real.log ((1 - 2 * α) / α) / (α * (1 - α))

theorem chen8D2_continuousOn : ContinuousOn chen8D2 (Icc (3 / 10) (1 / 3)) := by
  unfold chen8D2
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        continuousOn_id fun α hα => ?_
      obtain ⟨h1, h2⟩ := hα
      show α ≠ 0
      linarith
    · intro α hα; obtain ⟨h1, h2⟩ := hα
      have ha : 0 < α := by linarith
      have hb : 0 < 1 - 2 * α := by linarith
      exact (div_pos hb ha).ne'
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · intro α hα; obtain ⟨h1, h2⟩ := hα
    have ha : 0 < α := by linarith
    have hb : 0 < 1 - α := by linarith
    exact (mul_pos ha hb).ne'

theorem chen8D2_intervalIntegrable {a b : ℝ} (ha : 3 / 10 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 3) : IntervalIntegrable chen8D2 volume a b :=
  (chen8D2_continuousOn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- On `[lo, hi] ⊆ [3/10, 1/3]` the `δ₂` integrand is at most `r/(lo(1 − lo))` once
`log((1 − 2lo)/lo) ⩽ r`. -/
theorem chen8D2_le {lo hi α r : ℝ} (h1 : 3 / 10 ≤ lo) (h2 : hi ≤ 1 / 3)
    (hα : α ∈ Icc lo hi) (hr : Real.log ((1 - 2 * lo) / lo) ≤ r) :
    chen8D2 α ≤ r / (lo * (1 - lo)) := by
  obtain ⟨hα1, hα2⟩ := hα
  have hα0 : 0 < α := by linarith
  have hlo0 : 0 < lo := by linarith
  have hl0 : 0 ≤ Real.log ((1 - 2 * α) / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have hl : Real.log ((1 - 2 * α) / α) ≤ r := by
    refine le_trans (Real.log_le_log (by apply div_pos <;> linarith) ?_) hr
    rw [div_le_div_iff₀ hα0 hlo0]
    nlinarith
  have hlo : 0 < lo * (1 - lo) := mul_pos hlo0 (by linarith)
  have hmul : lo * (1 - lo) ≤ α * (1 - α) := by nlinarith
  unfold chen8D2
  calc Real.log ((1 - 2 * α) / α) / (α * (1 - α))
      ≤ r / (α * (1 - α)) := div_le_div_of_nonneg_right hl (by nlinarith)
    _ ≤ r / (lo * (1 - lo)) := div_le_div_of_nonneg_left (hl0.trans hl) hlo hmul

/-! ### The step tables -/

theorem chen8D1_int_le_tab_0 : ∫ α in (1 / 8 : ℝ)..(200 / 1600), chen8D1 α ≤ (0 : ℝ) := by
  rw [show (200 / 1600 : ℝ) = 1 / 8 by norm_num, intervalIntegral.integral_same]

theorem chen8D1_int_le_tab_1 :
    ∫ α in (1 / 8 : ℝ)..(207 / 1600), chen8D1 α ≤ (26023503 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 200 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_0
    (fun α hα => chen8D1_le (lo := 200 / 1600) (hi := 207 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (65058757 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_2 :
    ∫ α in (1 / 8 : ℝ)..(214 / 1600), chen8D1 α ≤ (50996670 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 207 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_1
    (fun α hα => chen8D1_le (lo := 207 / 1600) (hi := 214 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (64294978 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_3 :
    ∫ α in (1 / 8 : ℝ)..(221 / 1600), chen8D1 α ≤ (74984331 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 214 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_2
    (fun α hα => chen8D1_le (lo := 214 / 1600) (hi := 221 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (63525321 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_4 :
    ∫ α in (1 / 8 : ℝ)..(228 / 1600), chen8D1 α ≤ (98045064 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 221 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_3
    (fun α hα => chen8D1_le (lo := 221 / 1600) (hi := 228 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (62749694 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_5 :
    ∫ α in (1 / 8 : ℝ)..(235 / 1600), chen8D1 α ≤ (120231961 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 228 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_4
    (fun α hα => chen8D1_le (lo := 228 / 1600) (hi := 235 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (61968003 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_6 :
    ∫ α in (1 / 8 : ℝ)..(242 / 1600), chen8D1 α ≤ (141593281 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 235 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_5
    (fun α hα => chen8D1_le (lo := 235 / 1600) (hi := 242 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (61180155 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_7 :
    ∫ α in (1 / 8 : ℝ)..(249 / 1600), chen8D1 α ≤ (162173003 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 242 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_6
    (fun α hα => chen8D1_le (lo := 242 / 1600) (hi := 249 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (60386049 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_8 :
    ∫ α in (1 / 8 : ℝ)..(256 / 1600), chen8D1 α ≤ (182011308 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 249 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_7
    (fun α hα => chen8D1_le (lo := 249 / 1600) (hi := 256 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (59585588 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_9 :
    ∫ α in (1 / 8 : ℝ)..(263 / 1600), chen8D1 α ≤ (201144989 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 256 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_8
    (fun α hα => chen8D1_le (lo := 256 / 1600) (hi := 263 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (58778667 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_10 :
    ∫ α in (1 / 8 : ℝ)..(270 / 1600), chen8D1 α ≤ (219607811 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 263 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_9
    (fun α hα => chen8D1_le (lo := 263 / 1600) (hi := 270 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (57965182 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_11 :
    ∫ α in (1 / 8 : ℝ)..(277 / 1600), chen8D1 α ≤ (237430821 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 270 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_10
    (fun α hα => chen8D1_le (lo := 270 / 1600) (hi := 277 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (57145025 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_12 :
    ∫ α in (1 / 8 : ℝ)..(284 / 1600), chen8D1 α ≤ (254642622 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 277 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_11
    (fun α hα => chen8D1_le (lo := 277 / 1600) (hi := 284 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (56318086 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_13 :
    ∫ α in (1 / 8 : ℝ)..(291 / 1600), chen8D1 α ≤ (271269608 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 284 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_12
    (fun α hα => chen8D1_le (lo := 284 / 1600) (hi := 291 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (55484251 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_14 :
    ∫ α in (1 / 8 : ℝ)..(298 / 1600), chen8D1 α ≤ (287336178 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 291 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_13
    (fun α hα => chen8D1_le (lo := 291 / 1600) (hi := 298 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (54643406 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_15 :
    ∫ α in (1 / 8 : ℝ)..(305 / 1600), chen8D1 α ≤ (302864916 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 298 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_14
    (fun α hα => chen8D1_le (lo := 298 / 1600) (hi := 305 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (53795430 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_16 :
    ∫ α in (1 / 8 : ℝ)..(312 / 1600), chen8D1 α ≤ (317876759 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 305 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_15
    (fun α hα => chen8D1_le (lo := 305 / 1600) (hi := 312 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (52940201 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_17 :
    ∫ α in (1 / 8 : ℝ)..(319 / 1600), chen8D1 α ≤ (332391140 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 312 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_16
    (fun α hα => chen8D1_le (lo := 312 / 1600) (hi := 319 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (52077596 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_18 :
    ∫ α in (1 / 8 : ℝ)..(326 / 1600), chen8D1 α ≤ (346426116 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 319 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_17
    (fun α hα => chen8D1_le (lo := 319 / 1600) (hi := 326 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (51207485 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_19 :
    ∫ α in (1 / 8 : ℝ)..(333 / 1600), chen8D1 α ≤ (359998485 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 326 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_18
    (fun α hα => chen8D1_le (lo := 326 / 1600) (hi := 333 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (50329736 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_20 :
    ∫ α in (1 / 8 : ℝ)..(340 / 1600), chen8D1 α ≤ (373123889 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 333 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_19
    (fun α hα => chen8D1_le (lo := 333 / 1600) (hi := 340 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (49444215 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_21 :
    ∫ α in (1 / 8 : ℝ)..(347 / 1600), chen8D1 α ≤ (385816904 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 340 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_20
    (fun α hα => chen8D1_le (lo := 340 / 1600) (hi := 347 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (48550782 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_22 :
    ∫ α in (1 / 8 : ℝ)..(354 / 1600), chen8D1 α ≤ (398091126 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 347 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_21
    (fun α hα => chen8D1_le (lo := 347 / 1600) (hi := 354 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (47649295 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_23 :
    ∫ α in (1 / 8 : ℝ)..(361 / 1600), chen8D1 α ≤ (409959242 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 354 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_22
    (fun α hα => chen8D1_le (lo := 354 / 1600) (hi := 361 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (46739607 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_24 :
    ∫ α in (1 / 8 : ℝ)..(368 / 1600), chen8D1 α ≤ (421433100 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 361 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_23
    (fun α hα => chen8D1_le (lo := 361 / 1600) (hi := 368 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (45821568 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_25 :
    ∫ α in (1 / 8 : ℝ)..(375 / 1600), chen8D1 α ≤ (432523768 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 368 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_24
    (fun α hα => chen8D1_le (lo := 368 / 1600) (hi := 375 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (44895023 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_26 :
    ∫ α in (1 / 8 : ℝ)..(382 / 1600), chen8D1 α ≤ (443241589 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 375 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_25
    (fun α hα => chen8D1_le (lo := 375 / 1600) (hi := 382 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (43959812 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_27 :
    ∫ α in (1 / 8 : ℝ)..(389 / 1600), chen8D1 α ≤ (453596232 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 382 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_26
    (fun α hα => chen8D1_le (lo := 382 / 1600) (hi := 389 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (43015773 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_28 :
    ∫ α in (1 / 8 : ℝ)..(396 / 1600), chen8D1 α ≤ (463596734 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 389 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_27
    (fun α hα => chen8D1_le (lo := 389 / 1600) (hi := 396 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (42062736 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_29 :
    ∫ α in (1 / 8 : ℝ)..(403 / 1600), chen8D1 α ≤ (473251545 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 396 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_28
    (fun α hα => chen8D1_le (lo := 396 / 1600) (hi := 403 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (41100529 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_30 :
    ∫ α in (1 / 8 : ℝ)..(410 / 1600), chen8D1 α ≤ (482568562 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 403 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_29
    (fun α hα => chen8D1_le (lo := 403 / 1600) (hi := 410 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (40128974 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_31 :
    ∫ α in (1 / 8 : ℝ)..(417 / 1600), chen8D1 α ≤ (491555165 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 410 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_30
    (fun α hα => chen8D1_le (lo := 410 / 1600) (hi := 417 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (39147887 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_32 :
    ∫ α in (1 / 8 : ℝ)..(424 / 1600), chen8D1 α ≤ (500218246 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 417 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_31
    (fun α hα => chen8D1_le (lo := 417 / 1600) (hi := 424 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (38157079 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_33 :
    ∫ α in (1 / 8 : ℝ)..(431 / 1600), chen8D1 α ≤ (508564238 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 424 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_32
    (fun α hα => chen8D1_le (lo := 424 / 1600) (hi := 431 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (37156356 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_34 :
    ∫ α in (1 / 8 : ℝ)..(438 / 1600), chen8D1 α ≤ (516599142 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 431 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_33
    (fun α hα => chen8D1_le (lo := 431 / 1600) (hi := 438 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (36145517 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_35 :
    ∫ α in (1 / 8 : ℝ)..(445 / 1600), chen8D1 α ≤ (524328549 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 438 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_34
    (fun α hα => chen8D1_le (lo := 438 / 1600) (hi := 445 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (35124356 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_36 :
    ∫ α in (1 / 8 : ℝ)..(452 / 1600), chen8D1 α ≤ (531757661 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 445 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_35
    (fun α hα => chen8D1_le (lo := 445 / 1600) (hi := 452 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (34092659 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_37 :
    ∫ α in (1 / 8 : ℝ)..(459 / 1600), chen8D1 α ≤ (538891313 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 452 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_36
    (fun α hα => chen8D1_le (lo := 452 / 1600) (hi := 459 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (33050207 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_38 :
    ∫ α in (1 / 8 : ℝ)..(466 / 1600), chen8D1 α ≤ (545733988 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 459 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_37
    (fun α hα => chen8D1_le (lo := 459 / 1600) (hi := 466 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (31996774 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_39 :
    ∫ α in (1 / 8 : ℝ)..(473 / 1600), chen8D1 α ≤ (552289835 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 466 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_38
    (fun α hα => chen8D1_le (lo := 466 / 1600) (hi := 473 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (30932125 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D1_int_le_tab_40 :
    ∫ α in (1 / 8 : ℝ)..(480 / 1600), chen8D1 α ≤ (558562685 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 473 / 1600) (by norm_num) (by norm_num)
    (chen8D1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D1_int_le_tab_39
    (fun α hα => chen8D1_le (lo := 473 / 1600) (hi := 480 / 1600) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (29856020 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_0 : ∫ α in (3 / 10 : ℝ)..(90 / 300), chen8D2 α ≤ (0 : ℝ) := by
  rw [show (90 / 300 : ℝ) = 3 / 10 by norm_num, intervalIntegral.integral_same]

theorem chen8D2_int_le_tab_1 :
    ∫ α in (3 / 10 : ℝ)..(91 / 300), chen8D2 α ≤ (4566383 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 90 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_0
    (fun α hα => chen8D2_le (lo := 90 / 300) (hi := 91 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (28768208 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_2 :
    ∫ α in (3 / 10 : ℝ)..(92 / 300), chen8D2 α ≤ (8664787 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 91 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_1
    (fun α hα => chen8D2_le (lo := 91 / 300) (hi := 92 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (25982512 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_3 :
    ∫ α in (3 / 10 : ℝ)..(93 / 300), chen8D2 α ≤ (12298801 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 92 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_2
    (fun α hα => chen8D2_le (lo := 92 / 300) (hi := 93 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (23180162 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_4 :
    ∫ α in (3 / 10 : ℝ)..(94 / 300), chen8D2 α ≤ (15471607 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 93 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_3
    (fun α hα => chen8D2_le (lo := 93 / 300) (hi := 94 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (20359896 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_5 :
    ∫ α in (3 / 10 : ℝ)..(95 / 300), chen8D2 α ≤ (18185986 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 94 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_4
    (fun α hα => chen8D2_le (lo := 94 / 300) (hi := 95 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (17520409 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_6 :
    ∫ α in (3 / 10 : ℝ)..(96 / 300), chen8D2 α ≤ (20444320 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 95 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_5
    (fun α hα => chen8D2_le (lo := 95 / 300) (hi := 96 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (14660348 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_7 :
    ∫ α in (3 / 10 : ℝ)..(97 / 300), chen8D2 α ≤ (22248595 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 96 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_6
    (fun α hα => chen8D2_le (lo := 96 / 300) (hi := 97 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (11778304 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_8 :
    ∫ α in (3 / 10 : ℝ)..(98 / 300), chen8D2 α ≤ (23600403 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 97 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_7
    (fun α hα => chen8D2_le (lo := 97 / 300) (hi := 98 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (8872812 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_9 :
    ∫ α in (3 / 10 : ℝ)..(99 / 300), chen8D2 α ≤ (24500940 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 98 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_8
    (fun α hα => chen8D2_le (lo := 98 / 300) (hi := 99 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (5942343 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

theorem chen8D2_int_le_tab_10 :
    ∫ α in (3 / 10 : ℝ)..(100 / 300), chen8D2 α ≤ (24951008 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 99 / 300) (by norm_num) (by norm_num)
    (chen8D2_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chen8D2_int_le_tab_9
    (fun α hα => chen8D2_le (lo := 99 / 300) (hi := 100 / 300) (by norm_num) (by norm_num) hα
      (ChenMargin.log_le_of_le_expPoly (r := (2985297 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [ChenMargin.expPoly])))).trans (by norm_num)

/-- **`δ₁(1/8, 3/10)`**, from 40 steps: at most `0.558562685`. -/
theorem chen8D1_integral_le :
    chenDelta1Gen (1 / 8) (3 / 10) ≤ (558562685 / 1000000000 : ℝ) := by
  rw [chenDelta1Gen_eq (by norm_num) (by norm_num) (by norm_num)]
  have h := chen8D1_int_le_tab_40
  rw [show (480 / 1600 : ℝ) = 3 / 10 by norm_num] at h
  exact h

/-- **`δ₂(3/10)`**, from 10 steps: at most `0.024951008`. -/
theorem chen8D2_integral_le : chenDelta2Gen (3 / 10) ≤ (24951008 / 1000000000 : ℝ) := by
  rw [chenDelta2Gen_eq (by norm_num) (by norm_num)]
  have h := chen8D2_int_le_tab_10
  rw [show (100 / 300 : ℝ) = 1 / 3 by norm_num] at h
  exact h

/-! ### The comparison -/

/-- **Chen's constant comparison at `α = 1/8`**: `1/200 ⩽ M(1/8, 3/10, 1/1000)`.
Unconditional. The interval value is `≈ 0.0115`. This is a margin, not the endpoint. -/
theorem chenMargin8_ge : (1 : ℝ) / 200 ≤ chenMarginGen (1 / 8) (3 / 10) (1 / 1000) := by
  unfold chenMarginGen
  rw [arg_main]
  have hS2 : (∫ t in (1 / 8 : ℝ)..(3 / 10), sieveF0 ((1 / 2 - 1 / 1000 - t) / (1 / 8)) / t) =
      Real.log (4488 / 995) / (499 / 125) := chen8G_integral_eq
  have hF : sieveF0 (6 * (1 / 2 - 1 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (1 / 2 - 1 / 1000) = 2994 / 1000 by norm_num]
    exact sieveF0_of_le (by norm_num)
  rw [hS2, hF]
  have h1 := sieveSmallF0_eight_ge
  have h2 := log_S2_le
  have h3 := chen8D1_integral_le
  have h4 := chen8D2_integral_le
  have h2' : Real.log (4488 / 995) / (499 / 125) ≤ (37660493 / 25000000 : ℝ) / (499 / 125) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  nlinarith

/-- `M(1/8, 3/10, 1/1000) > 0`. -/
theorem chenMargin8_pos : 0 < chenMarginGen (1 / 8) (3 / 10) (1 / 1000) :=
  lt_of_lt_of_le (by norm_num) chenMargin8_ge

end PsiQ2.ChenMargin8
