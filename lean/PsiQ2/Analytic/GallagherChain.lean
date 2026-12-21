import PsiQ2.Analytic.MidpointSobolev
import PsiQ2.Analytic.CircleIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The Gallagher chain: the specialization of the midpoint Sobolev inequality

The exact chain the large sieve assembly consumes, proved once:

1. `sobolev_normsq` — the midpoint Sobolev inequality applied to `‖U‖²`:
   `‖U x₀‖² ≤ (1/δ)∫‖U‖² + ∫‖U‖‖U'‖`, using `|(‖U‖²)'| ≤ 2‖U‖‖U'‖`; the
   factor `1/2` of the midpoint form turns the cross-term coefficient into `1`.
2. `integral_mul_sq_le` — Cauchy–Schwarz for integrals by the discriminant of
   the nonnegative quadratic `t ↦ ∫(f + t g)²`.
3. `cross_term_bound` — for the translated trigonometric sum,
   `∫₀¹ ‖U‖‖U'‖ ≤ 2π⌊N/2⌋ · Σ‖aₙ‖²`, from the two Parseval identities and
   the frequency-deviation bound.

Zero arithmetic content: one-variable calculus of exponential sums. Statement
shapes fixed by the audit `docs/sg_large_sieve.md` §4.3.
-/

namespace PsiQ2

open intervalIntegral

/-- **The midpoint Sobolev inequality for the squared norm.** -/
theorem sobolev_normsq (U U' : ℝ → ℂ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (hU : ∀ x ∈ Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), HasDerivAt U (U' x) x)
    (hU' : ContinuousOn U' (Set.Icc (x₀ - δ / 2) (x₀ + δ / 2))) :
    ‖U x₀‖ ^ 2 ≤ (1 / δ) * (∫ x in (x₀ - δ / 2)..(x₀ + δ / 2), ‖U x‖ ^ 2) +
      ∫ x in (x₀ - δ / 2)..(x₀ + δ / 2), ‖U x‖ * ‖U' x‖ := by
  set a := x₀ - δ / 2 with ha
  set b := x₀ + δ / 2 with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hUc : ContinuousOn U (Set.Icc a b) :=
    fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun y => (((‖U y‖ ^ 2 : ℝ)) : ℂ))
        (((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ) x := fun x hx =>
    HasDerivAt.ofReal_comp (f := fun y => ‖U y‖ ^ 2) (hU x hx).norm_sq
  have hinner : ContinuousOn (fun x => (2 * inner ℝ (U x) (U' x) : ℝ)) (Set.Icc a b) :=
    continuousOn_const.mul (hUc.inner hU')
  have hf'c : ContinuousOn (fun x => (((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hinner
  have key := midpoint_sobolev (fun y => (((‖U y‖ ^ 2 : ℝ)) : ℂ))
    (fun x => (((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ)) x₀ δ hδ hderiv hf'c
  have hnf : ∀ x, ‖(((‖U x‖ ^ 2 : ℝ)) : ℂ)‖ = ‖U x‖ ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [hnf] at key
  have hI : (1 / 2 : ℝ) * ∫ x in a..b, ‖(((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ)‖ ≤
      ∫ x in a..b, ‖U x‖ * ‖U' x‖ := by
    have hc1 : ContinuousOn (fun x => ‖(((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ)‖) (Set.Icc a b) :=
      hf'c.norm
    have hc2 : ContinuousOn (fun x => 2 * (‖U x‖ * ‖U' x‖)) (Set.Icc a b) :=
      continuousOn_const.mul (hUc.norm.mul hU'.norm)
    have hi1 : IntervalIntegrable (fun x => ‖(((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ)‖)
        MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hc1.integrableOn_Icc
    have hi2 : IntervalIntegrable (fun x => 2 * (‖U x‖ * ‖U' x‖))
        MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hc2.integrableOn_Icc
    have hmono : ∫ x in a..b, ‖(((2 * inner ℝ (U x) (U' x) : ℝ)) : ℂ)‖ ≤
        ∫ x in a..b, 2 * (‖U x‖ * ‖U' x‖) := by
      refine intervalIntegral.integral_mono_on hab hi1 hi2 ?_
      intro x _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
      have h1 := abs_real_inner_le_norm (U x) (U' x)
      nlinarith [h1]
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  linarith

/-- **Cauchy–Schwarz for integrals**, by the discriminant of the nonnegative
quadratic `t ↦ ∫(f + t g)²`. -/
theorem integral_mul_sq_le (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  have hI : ∀ h : ℝ → ℝ, Continuous h → IntervalIntegrable h MeasureTheory.volume a b :=
    fun h hh => hh.intervalIntegrable a b
  have hq : ∀ t : ℝ, 0 ≤ (∫ x in a..b, g x ^ 2) * (t * t) +
      (2 * ∫ x in a..b, f x * g x) * t + ∫ x in a..b, f x ^ 2 := by
    intro t
    have hexp : (∫ x in a..b, g x ^ 2) * (t * t) +
        (2 * ∫ x in a..b, f x * g x) * t + ∫ x in a..b, f x ^ 2 =
        ∫ x in a..b, (f x + t * g x) ^ 2 := by
      have e : ∀ x, (f x + t * g x) ^ 2 =
          f x ^ 2 + (2 * t) * (f x * g x) + (t * t) * g x ^ 2 := fun x => by ring
      simp_rw [e]
      have i1 : IntervalIntegrable (fun x => f x ^ 2) MeasureTheory.volume a b :=
        hI _ (hf.pow 2)
      have i2 : IntervalIntegrable (fun x => (2 * t) * (f x * g x)) MeasureTheory.volume a b :=
        (hI _ (hf.mul hg)).const_mul _
      have i3 : IntervalIntegrable (fun x => (t * t) * g x ^ 2) MeasureTheory.volume a b :=
        (hI _ (hg.pow 2)).const_mul _
      have i12 : IntervalIntegrable (fun x => f x ^ 2 + (2 * t) * (f x * g x))
          MeasureTheory.volume a b := i1.add i2
      rw [intervalIntegral.integral_add i12 i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hexp]
    exact intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- The translated sum is continuous. -/
theorem continuous_translatedTrigSum (a : ℕ → ℂ) (M N : ℕ) :
    Continuous (translatedTrigSum a M N) := by
  have : translatedTrigSum a M N = shiftedTrigSum a M N (↑(centerFreq M N)) := rfl
  rw [this]; exact continuous_shiftedTrigSum a M N _

/-- Its derivative is continuous — a shifted trigonometric sum. -/
theorem continuous_deriv_translatedTrigSum (a : ℕ → ℂ) (M N : ℕ) :
    Continuous (deriv (translatedTrigSum a M N)) := by
  have hfun : deriv (translatedTrigSum a M N) = fun x => shiftedTrigSum
      (fun n => a n * ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I))
      M N (↑(centerFreq M N)) x := funext (deriv_translated_eq_shifted a M N)
  rw [hfun]
  exact continuous_shiftedTrigSum _ M N _

/-- Its derivative is `1`-periodic. -/
theorem periodic_deriv_translatedTrigSum (a : ℕ → ℂ) (M N : ℕ) :
    Function.Periodic (deriv (translatedTrigSum a M N)) 1 := by
  intro x
  have hp : (fun y => translatedTrigSum a M N (y + 1)) = translatedTrigSum a M N :=
    funext (translatedTrigSum_periodic a M N)
  have h := deriv_comp_add_const (f := translatedTrigSum a M N) (a := (1 : ℝ)) (x := x)
  rw [hp] at h
  exact h.symm

/-- **The cross-term bound for the translated trigonometric sum**:
`∫₀¹ ‖U‖‖U'‖ ≤ 2π⌊N/2⌋ · Σ‖aₙ‖²`. -/
theorem cross_term_bound (a : ℕ → ℂ) (M N : ℕ) :
    ∫ x in (0:ℝ)..1, ‖translatedTrigSum a M N x‖ * ‖deriv (translatedTrigSum a M N) x‖ ≤
      2 * Real.pi * ((N / 2 : ℕ) : ℝ) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  set A := ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 with hA
  have hAnn : 0 ≤ A := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hUcont := continuous_translatedTrigSum a M N
  have hDcont := continuous_deriv_translatedTrigSum a M N
  have hcs := integral_mul_sq_le (fun x => ‖translatedTrigSum a M N x‖)
    (fun x => ‖deriv (translatedTrigSum a M N) x‖) 0 1 zero_le_one hUcont.norm hDcont.norm
  rw [parseval_translated, parseval_deriv_translated] at hcs
  have hW := freq_energy_le a M N
  set W := ∑ n ∈ Finset.Ico M (M + N), ((((n - centerFreq M N : ℤ)) : ℝ)) ^ 2 * ‖a n‖ ^ 2
    with hWdef
  set R := 2 * Real.pi * ((N / 2 : ℕ) : ℝ) * A with hR
  have hRnn : 0 ≤ R := by positivity
  have hsq : (∫ x in (0:ℝ)..1, ‖translatedTrigSum a M N x‖ *
      ‖deriv (translatedTrigSum a M N) x‖) ^ 2 ≤ R ^ 2 := by
    refine hcs.trans ?_
    have h4 : 4 * Real.pi ^ 2 * W ≤ 4 * Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 * A) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    calc A * (4 * Real.pi ^ 2 * W) ≤ A * (4 * Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 * A)) :=
          mul_le_mul_of_nonneg_left h4 hAnn
      _ = R ^ 2 := by rw [hR]; ring
  have hInn : 0 ≤ ∫ x in (0:ℝ)..1, ‖translatedTrigSum a M N x‖ *
      ‖deriv (translatedTrigSum a M N) x‖ :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (pow_le_pow_iff_left₀ hInn hRnn two_ne_zero).mp hsq

end PsiQ2
