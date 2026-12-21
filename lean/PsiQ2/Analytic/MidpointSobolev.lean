import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The midpoint Sobolev inequality

For a continuously differentiable `f : ℝ → ℂ` on the interval of length `δ`
centred at `x₀`,

```text
‖f x₀‖ ≤ (1/δ) ∫ ‖f‖ + (1/2) ∫ ‖f'‖
```

with the constants exactly `1/δ` and `1/2` — the tent-weight integration by
parts on the two half-intervals, the midpoint essential (Jameson, LS1.2).

**This theorem has zero arithmetic content**: it is a reusable piece of
one-variable calculus. Statement shape fixed by the audit
`docs/sg_large_sieve.md` §4.3.
-/

namespace PsiQ2

open intervalIntegral

/-- Integration by parts against the tent weight `t ↦ t - c` on `[p, q]`. -/
theorem tent_parts (f f' : ℝ → ℂ) (c p q : ℝ) (hpq : p ≤ q)
    (hf : ∀ x ∈ Set.Icc p q, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc p q)) :
    ∫ x in p..q, ((x - c : ℝ) : ℂ) * f' x =
      ((q - c : ℝ) : ℂ) * f q - ((p - c : ℝ) : ℂ) * f p - ∫ x in p..q, f x := by
  have hcont : ContinuousOn f (Set.uIcc p q) := by
    rw [Set.uIcc_of_le hpq]
    exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hu : ∀ x : ℝ, HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ)) 1 x := by
    intro x
    have h0 : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
    have h := HasDerivAt.ofReal_comp h0
    simpa using h
  have hucont : ContinuousOn (fun t : ℝ => ((t - c : ℝ) : ℂ)) (Set.uIcc p q) :=
    fun x _ => (hu x).continuousAt.continuousWithinAt
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => ((t - c : ℝ) : ℂ)) (v := f) (u' := fun _ => (1 : ℂ)) (v' := f')
    (a := p) (b := q) hucont hcont (fun x _ => hu x)
    (fun x hx => by
      rw [min_eq_left hpq, max_eq_right hpq] at hx
      exact hf x ⟨hx.1.le, hx.2.le⟩)
    intervalIntegrable_const
    (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpq]
      exact hf'.integrableOn_Icc)
  simpa using key

/-- Norm bound for a tent-weighted integral: if `‖t - c‖ ≤ h` on `[p, q]` then
`‖∫ (t - c) f'‖ ≤ h ∫ ‖f'‖`. -/
theorem tent_norm_le (f' : ℝ → ℂ) (c p q h : ℝ) (hpq : p ≤ q)
    (hf' : ContinuousOn f' (Set.Icc p q))
    (hb : ∀ x ∈ Set.Icc p q, |x - c| ≤ h) :
    ‖∫ x in p..q, ((x - c : ℝ) : ℂ) * f' x‖ ≤ h * ∫ x in p..q, ‖f' x‖ := by
  have hint : IntervalIntegrable (fun x => ‖f' x‖) MeasureTheory.volume p q := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpq]
    exact hf'.norm.integrableOn_Icc
  have hint2 : IntervalIntegrable (fun x => ‖((x - c : ℝ) : ℂ) * f' x‖)
      MeasureTheory.volume p q := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpq]
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.norm (ContinuousOn.mul ?_ hf')
    exact (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
  calc ‖∫ x in p..q, ((x - c : ℝ) : ℂ) * f' x‖
      ≤ ∫ x in p..q, ‖((x - c : ℝ) : ℂ) * f' x‖ :=
        intervalIntegral.norm_integral_le_integral_norm hpq
    _ ≤ ∫ x in p..q, h * ‖f' x‖ := by
        refine intervalIntegral.integral_mono_on hpq hint2 (hint.const_mul h) ?_
        intro x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    _ = h * ∫ x in p..q, ‖f' x‖ := by rw [intervalIntegral.integral_const_mul]

/-- **The midpoint Sobolev inequality**, constants exactly `1/δ` and `1/2`.

A reusable piece of one-variable calculus with zero arithmetic content. -/
theorem midpoint_sobolev (f f' : ℝ → ℂ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (x₀ - δ / 2) (x₀ + δ / 2))) :
    ‖f x₀‖ ≤ (1 / δ) * (∫ x in (x₀ - δ / 2)..(x₀ + δ / 2), ‖f x‖) +
      (1 / 2) * ∫ x in (x₀ - δ / 2)..(x₀ + δ / 2), ‖f' x‖ := by
  set a := x₀ - δ / 2 with ha
  set b := x₀ + δ / 2 with hb
  have hax : a ≤ x₀ := by rw [ha]; linarith
  have hxb : x₀ ≤ b := by rw [hb]; linarith
  have hab : a ≤ b := hax.trans hxb
  have hfL : ∀ x ∈ Set.Icc a x₀, HasDerivAt f (f' x) x :=
    fun x hx => hf x ⟨hx.1, hx.2.trans hxb⟩
  have hfR : ∀ x ∈ Set.Icc x₀ b, HasDerivAt f (f' x) x :=
    fun x hx => hf x ⟨hax.trans hx.1, hx.2⟩
  have hf'L : ContinuousOn f' (Set.Icc a x₀) := hf'.mono (Set.Icc_subset_Icc le_rfl hxb)
  have hf'R : ContinuousOn f' (Set.Icc x₀ b) := hf'.mono (Set.Icc_subset_Icc hax le_rfl)
  have hfc : ContinuousOn f (Set.Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : ∀ p q, a ≤ p → p ≤ q → q ≤ b → IntervalIntegrable f MeasureTheory.volume p q := by
    intro p q hp hpq hq
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpq]
    exact (hfc.mono (Set.Icc_subset_Icc hp hq)).integrableOn_Icc
  have hL := tent_parts f f' a a x₀ hax hfL hf'L
  have hR := tent_parts f f' b x₀ b hxb hfR hf'R
  have hsplit : ∫ x in a..b, f x = (∫ x in a..x₀, f x) + ∫ x in x₀..b, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hfi a x₀ le_rfl hax hxb)
      (hfi x₀ b hax hxb le_rfl)).symm
  -- the exact identity: δ · f x₀ = ∫ f + ∫ (t-a) f' + ∫ (t-b) f'
  have hid : (δ : ℂ) * f x₀ = (∫ x in a..b, f x) +
      (∫ x in a..x₀, ((x - a : ℝ) : ℂ) * f' x) + ∫ x in x₀..b, ((x - b : ℝ) : ℂ) * f' x := by
    rw [hL, hR, hsplit]
    have e1 : ((x₀ - a : ℝ) : ℂ) = ((δ / 2 : ℝ) : ℂ) := by congr 1; rw [ha]; ring
    have e2 : ((x₀ - b : ℝ) : ℂ) = -((δ / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]; congr 1; rw [hb]; ring
    have e3 : ((a - a : ℝ) : ℂ) = 0 := by simp
    have e4 : ((b - b : ℝ) : ℂ) = 0 := by simp
    rw [e1, e2, e3, e4]
    have e5 : ((δ / 2 : ℝ) : ℂ) = (δ : ℂ) / 2 := by push_cast; ring
    rw [e5]
    ring
  have hn : δ * ‖f x₀‖ ≤ (∫ x in a..b, ‖f x‖) +
      (δ / 2) * ∫ x in a..b, ‖f' x‖ := by
    have h1 : ‖(δ : ℂ) * f x₀‖ = δ * ‖f x₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    have hJ : ‖∫ x in a..b, f x‖ ≤ ∫ x in a..b, ‖f x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hI1 := tent_norm_le f' a a x₀ (δ / 2) hax hf'L (by
      intro x hx
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2, hb])
    have hI2 := tent_norm_le f' b x₀ b (δ / 2) hxb hf'R (by
      intro x hx
      rw [abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.1, ha])
    have hint : IntervalIntegrable (fun x => ‖f' x‖) MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hf'.norm.integrableOn_Icc
    have hintL : IntervalIntegrable (fun x => ‖f' x‖) MeasureTheory.volume a x₀ :=
      hint.mono_set (by rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl hxb)
    have hintR : IntervalIntegrable (fun x => ‖f' x‖) MeasureTheory.volume x₀ b :=
      hint.mono_set (by rw [Set.uIcc_of_le hxb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hax le_rfl)
    have hsplit' : ∫ x in a..b, ‖f' x‖ = (∫ x in a..x₀, ‖f' x‖) + ∫ x in x₀..b, ‖f' x‖ :=
      (intervalIntegral.integral_add_adjacent_intervals hintL hintR).symm
    have hT1 := norm_add_le ((∫ x in a..b, f x) + (∫ x in a..x₀, ((x - a : ℝ) : ℂ) * f' x))
      (∫ x in x₀..b, ((x - b : ℝ) : ℂ) * f' x)
    have hT2 := norm_add_le (∫ x in a..b, f x) (∫ x in a..x₀, ((x - a : ℝ) : ℂ) * f' x)
    have hnorm : ‖(δ : ℂ) * f x₀‖ ≤ (∫ x in a..b, ‖f x‖) +
        (δ / 2) * ((∫ x in a..x₀, ‖f' x‖) + ∫ x in x₀..b, ‖f' x‖) := by
      rw [hid]
      nlinarith [hT1, hT2, hJ, hI1, hI2]
    rw [h1] at hnorm
    rw [hsplit']
    exact hnorm
  have hδ' : 0 < δ := hδ
  calc ‖f x₀‖ = (δ * ‖f x₀‖) / δ := by field_simp
    _ ≤ ((∫ x in a..b, ‖f x‖) + (δ / 2) * ∫ x in a..b, ‖f' x‖) / δ := by gcongr
    _ = (1 / δ) * (∫ x in a..b, ‖f x‖) + (1 / 2) * ∫ x in a..b, ‖f' x‖ := by
        field_simp

end PsiQ2
