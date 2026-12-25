import PsiQ2.SophieGermain.LowerBound.ChenAssemblyGen
import PsiQ2.SophieGermain.LowerBound.SwitchedGrid8

/-!
# Brief 102: shared numerics for the instances at `13/96` and at `(1/8, 147/500)`

Three pieces used by both instances, each proved once:

* **the cover threshold `2001/2000`** (`eventually_four_mul_add_three_lt_tc`,
  `four_mul_add_three_lt_of_tc`): the frozen `four_mul_add_three_lt_of` uses the threshold
  `201/200`; any threshold above `1` holds eventually, and `2001/2000` is the one the grid at
  `13/96` needs (Brief 101, notes §56.1). From `p₁ ⩾ x^a`, `p₂ ⩾ x^b` and
  `2001/2000 ⩽ a + 2b`: eventually `p₁p₂² > 4x + 3`;
* **the `S₂` integral in closed form** for `θ/4 ⩽ α ⩽ β < θ`, `θ = 499/1000`
  (`chenS2_integral_eq`): on `[α, β]` the argument `(θ − t)/α` is at most `3`, so
  `F₀ = 1/u` and `∫_α^β F₀((θ − t)/α)/t dt = log(β(θ − α)/(α(θ − β)))/(θ/α)`; Brief 97's
  `chen8G_integral_eq` is the case `(1/8, 3/10)`;
* **the `δ₁`, `δ₂` integrands** for general `β` (`chenD1G_le`, `chenD2G_le`): upper bounds on
  a step `[lo, hi]`, for the step tables of the exact margins.

Unconditional; inequalities about explicit real functions. Nothing here is new.
-/

namespace PsiQ2.ChenNumericsGen

open Real intervalIntegral MeasureTheory Set Filter PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral

/-! ### The cover threshold `2001/2000` -/

/-- Eventually `4x + 3 < x^{2001/2000}`. -/
theorem eventually_four_mul_add_three_lt_tc :
    ∀ᶠ x : ℕ in atTop, 4 * (x : ℝ) + 3 < (x : ℝ) ^ ((2001 : ℝ) / 2000) := by
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 2000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 8, eventually_ge_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have : (x : ℝ) ^ ((2001 : ℝ) / 2000) = x * x ^ ((1 : ℝ) / 2000) := by
    rw [show (2001 : ℝ) / 2000 = 1 + 1 / 2000 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  rw [this]
  nlinarith

/-- **The cover lemma at threshold `2001/2000`**: from `p₁ ⩾ x^a`, `p₂ ⩾ x^b`,
`2001/2000 ⩽ a + 2b` and `4x + 3 < x^{2001/2000}`: `p₁p₂² > 4x + 3`. The frozen
`four_mul_add_three_lt_of` with its threshold `201/200` replaced. -/
theorem four_mul_add_three_lt_of_tc {x p₁ p₂ : ℕ} {a b : ℝ} (hx : 1 ≤ x)
    (h4 : 4 * (x : ℝ) + 3 < (x : ℝ) ^ ((2001 : ℝ) / 2000))
    (h1 : (x : ℝ) ^ a ≤ p₁) (h2 : (x : ℝ) ^ b ≤ p₂) (hab : 2001 / 2000 ≤ a + 2 * b) :
    4 * (x : ℝ) + 3 < (p₁ : ℝ) * p₂ ^ 2 := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hsq : ((x : ℝ) ^ b) ^ 2 ≤ (p₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hpow : (x : ℝ) ^ ((2001 : ℝ) / 2000) ≤ (x : ℝ) ^ a * ((x : ℝ) ^ b) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  calc 4 * (x : ℝ) + 3 < _ := h4
    _ ≤ _ := hpow
    _ ≤ (p₁ : ℝ) * p₂ ^ 2 := mul_le_mul h1 hsq (by positivity) (by positivity)

/-! ### The `S₂` integral in closed form -/

/-- **The `S₂` integral at general `α`**: for `θ = 499/1000`, `0 < α ⩽ β < θ` and
`θ − α ⩽ 3α`, `∫_α^β F₀((θ − t)/α)/t dt = log(β(θ − α)/(α(θ − β)))/(θ/α)`. -/
theorem chenS2_integral_eq {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 499 / 1000)
    (h3 : 499 / 1000 - α ≤ 3 * α) :
    ∫ t in α..β, sieveF0 ((499 / 1000 - t) / α) / t =
      Real.log (β * (499 / 1000 - α) / (α * (499 / 1000 - β))) / ((499 / 1000) / α) := by
  set θ : ℝ := 499 / 1000 with hθ
  have key : ∀ x ∈ uIcc α β, 0 < x ∧ 0 < θ - x := by
    intro x hx
    rw [uIcc_of_le hαβ] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcongr : EqOn (fun t => sieveF0 ((θ - t) / α) / t) (fun t => α / (t * (θ - t)))
      (uIcc α β) := by
    intro t ht
    obtain ⟨ht0, htθ⟩ := key t ht
    rw [uIcc_of_le hαβ] at ht
    beta_reduce
    have hle : (θ - t) / α ≤ 3 := by
      rw [div_le_iff₀ hα]; linarith [ht.1]
    rw [sieveF0_of_le hle]
    field_simp
  rw [integral_congr hcongr]
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (x / (θ - x)) / (θ / α))]
  · have e1 : Real.log (β / (θ - β)) - Real.log (α / (θ - α)) =
        Real.log (β * (θ - α) / (α * (θ - β))) := by
      have hb0 : 0 < β := by linarith
      have hθb : 0 < θ - β := by linarith
      have hθa : 0 < θ - α := by linarith
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [← e1]
    ring
  · intro x hx
    obtain ⟨hx0, hx1⟩ := key x hx
    have h1 : HasDerivAt (fun x => x / (θ - x))
        ((1 * (θ - x) - x * (-1)) / (θ - x) ^ 2) x := by
      have := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub θ) hx1.ne'
      convert this using 1
    have h2 := (h1.log (div_pos hx0 hx1).ne').div_const (θ / α)
    convert h2 using 1
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := key x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hx2 : x * (θ - x) ≠ 0 := by positivity
    exact continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hx2

/-! ### The `δ₁` integrand for general `β` -/

/-- The `δ₁` integrand at switching exponent `β`: `log((1 − a − β)/β)/(a(1 − a))`. -/
noncomputable def chenD1G (β a : ℝ) : ℝ := Real.log ((1 - a - β) / β) / (a * (1 - a))

/-- `δ₁(α, β)` is the integral of `chenD1G β`. -/
theorem chenDelta1Gen_eq_D1G {α β : ℝ} (h0 : 0 < α) (hab : α ≤ β) (hb : β ≤ 1 / 3) :
    chenDelta1Gen α β = ∫ a in α..β, chenD1G β a :=
  chenDelta1Gen_eq h0 hab hb

theorem chenD1G_continuousOn {β lo : ℝ} (hlo : 0 < lo) (hβ : β ≤ 1 / 3) (hlβ : lo ≤ β) :
    ContinuousOn (chenD1G β) (Icc lo β) := by
  unfold chenD1G
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.log ?_ ?_
    · exact ((continuous_const.sub continuous_id).sub continuous_const).div_const _ |>.continuousOn
    · intro a ha
      obtain ⟨_, h2⟩ := ha
      have ha : 0 < 1 - a - β := by linarith
      exact (div_pos ha (by linarith)).ne'
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · intro a ha
    obtain ⟨h1, h2⟩ := ha
    have ha : 0 < a := by linarith
    have hb : 0 < 1 - a := by linarith
    exact (mul_pos ha hb).ne'

theorem chenD1G_intervalIntegrable {β lo a b : ℝ} (hlo : 0 < lo) (hβ : β ≤ 1 / 3)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ β) : IntervalIntegrable (chenD1G β) volume a b :=
  ((chenD1G_continuousOn hlo hβ ((ha.trans hab).trans hb)).mono
    (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- On `[lo, hi] ⊆ (0, β]`, `β ⩽ 1/3`, the `δ₁` integrand is at most `r/(lo(1 − lo))` once
`log((1 − lo − β)/β) ⩽ r`. -/
theorem chenD1G_le {β lo hi a r : ℝ} (h1 : 0 < lo) (h2 : hi ≤ β) (hβ : β ≤ 1 / 3)
    (ha : a ∈ Icc lo hi) (hr : Real.log ((1 - lo - β) / β) ≤ r) :
    chenD1G β a ≤ r / (lo * (1 - lo)) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 ≤ Real.log ((1 - a - β) / β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
  have hl : Real.log ((1 - a - β) / β) ≤ r := by
    refine le_trans (Real.log_le_log (by apply div_pos <;> linarith) ?_) hr
    exact div_le_div_of_nonneg_right (by linarith) hβ0.le
  have hlo : 0 < lo * (1 - lo) := mul_pos h1 (by linarith)
  have hmul : lo * (1 - lo) ≤ a * (1 - a) := by nlinarith
  unfold chenD1G
  calc Real.log ((1 - a - β) / β) / (a * (1 - a))
      ≤ r / (a * (1 - a)) := div_le_div_of_nonneg_right hl (by nlinarith)
    _ ≤ r / (lo * (1 - lo)) := div_le_div_of_nonneg_left (hl0.trans hl) hlo hmul

/-! ### The `δ₂` integrand on `[1/4, 1/3]` -/

/-- `δ₂(β)` is the integral of Brief 97's `chen8D2`. -/
theorem chenDelta2Gen_eq_D2 {β : ℝ} (h0 : 0 < β) (hb : β ≤ 1 / 3) :
    chenDelta2Gen β = ∫ a in β..(1 / 3 : ℝ), ChenMargin8.chen8D2 a :=
  chenDelta2Gen_eq h0 hb

theorem chenD2G_continuousOn : ContinuousOn ChenMargin8.chen8D2 (Icc (1 / 4) (1 / 3)) := by
  unfold ChenMargin8.chen8D2
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        continuousOn_id fun a ha => ?_
      obtain ⟨h1, h2⟩ := ha
      show a ≠ 0
      linarith
    · intro a ha; obtain ⟨h1, h2⟩ := ha
      have ha : 0 < a := by linarith
      have hb : 0 < 1 - 2 * a := by linarith
      exact (div_pos hb ha).ne'
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · intro a ha; obtain ⟨h1, h2⟩ := ha
    have ha : 0 < a := by linarith
    have hb : 0 < 1 - a := by linarith
    exact (mul_pos ha hb).ne'

theorem chenD2G_intervalIntegrable {a b : ℝ} (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 3) :
    IntervalIntegrable ChenMargin8.chen8D2 volume a b :=
  (chenD2G_continuousOn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- On `[lo, hi] ⊆ [1/4, 1/3]` the `δ₂` integrand is at most `r/(lo(1 − lo))` once
`log((1 − 2lo)/lo) ⩽ r`. -/
theorem chenD2G_le {lo hi a r : ℝ} (h1 : 1 / 4 ≤ lo) (h2 : hi ≤ 1 / 3)
    (ha : a ∈ Icc lo hi) (hr : Real.log ((1 - 2 * lo) / lo) ≤ r) :
    ChenMargin8.chen8D2 a ≤ r / (lo * (1 - lo)) := by
  obtain ⟨ha1, ha2⟩ := ha
  have ha0 : 0 < a := by linarith
  have hlo0 : 0 < lo := by linarith
  have hl0 : 0 ≤ Real.log ((1 - 2 * a) / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  have hl : Real.log ((1 - 2 * a) / a) ≤ r := by
    refine le_trans (Real.log_le_log (by apply div_pos <;> linarith) ?_) hr
    rw [div_le_div_iff₀ ha0 hlo0]
    nlinarith
  have hlo : 0 < lo * (1 - lo) := mul_pos hlo0 (by linarith)
  have hmul : lo * (1 - lo) ≤ a * (1 - a) := by nlinarith
  unfold ChenMargin8.chen8D2
  calc Real.log ((1 - 2 * a) / a) / (a * (1 - a))
      ≤ r / (a * (1 - a)) := div_le_div_of_nonneg_right hl (by nlinarith)
    _ ≤ r / (lo * (1 - lo)) := div_le_div_of_nonneg_left (hl0.trans hl) hlo hmul

end PsiQ2.ChenNumericsGen
