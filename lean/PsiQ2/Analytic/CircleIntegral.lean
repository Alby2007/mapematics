import PsiQ2.Analytic.TrigSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle integration: orthogonality and Parseval

The finite Fourier orthogonality of the circle exponential and the Parseval
identity of windowed trigonometric sums, in the exact shapes the large sieve
assembly consumes. Each calculus instance is stated and proved — the
orthogonality is FTC against the explicit antiderivative, never gestured at.

**This module is infrastructure**: one-variable calculus of exponential
sums — zero arithmetic content. Statement shapes fixed by the audit
`docs/sg_large_sieve.md` §4.2 item 4.
-/

namespace PsiQ2

open intervalIntegral Complex

/-- The slope constant `2π i k` is nonzero for nonzero real `k`. -/
private theorem slope_ne_zero {k : ℝ} (hk : k ≠ 0) :
    ((↑(2 * Real.pi * k) : ℂ) * Complex.I) ≠ 0 := by
  have hreal : 2 * Real.pi * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hk
  have hcast : ((2 * Real.pi * k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hreal
  exact mul_ne_zero hcast Complex.I_ne_zero

/-- The explicit antiderivative: `x ↦ e(kx)/(2πik)` differentiates to
`x ↦ e(kx)` — the exact calculus fact circle orthogonality is. -/
private theorem hasDerivAt_circleExp_antideriv {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => circleExp (k * y) * ((↑(2 * Real.pi * k) : ℂ) * Complex.I)⁻¹)
      (circleExp (k * x)) x := by
  have hsc := hasDerivAt_circleExp_scaled k x
  have hmul := hsc.mul_const ((↑(2 * Real.pi * k) : ℂ) * Complex.I)⁻¹
  have hsimpl : circleExp (k * x) * ((↑(2 * Real.pi * k) : ℂ) * Complex.I) *
      ((↑(2 * Real.pi * k) : ℂ) * Complex.I)⁻¹ = circleExp (k * x) :=
    mul_inv_cancel_right₀ (slope_ne_zero hk) _
  rw [hsimpl] at hmul
  exact hmul

/-- The scaled circle exponential is continuous. -/
theorem continuous_circleExp_scaled (k : ℝ) : Continuous (fun y => circleExp (k * y)) :=
  continuous_circleExp.comp (continuous_const.mul continuous_id)

/-- **Finite Fourier orthogonality**, nonzero case: for a nonzero integer
frequency `k`, the circle integral of `e(kx)` vanishes — proved by the
fundamental theorem of calculus against the explicit antiderivative, the
endpoint values collapsing through the integer periodicity `e(k) = 1`. -/
theorem circleOrthogonality {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..1, circleExp ((k : ℝ) * x) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun y => circleExp ((k : ℝ) * y) * ((↑(2 * Real.pi * k) : ℂ) * Complex.I)⁻¹)
        (circleExp ((k : ℝ) * x)) x :=
    fun x _ => hasDerivAt_circleExp_antideriv hkR x
  have hint : IntervalIntegrable (fun y => circleExp ((k : ℝ) * y))
      MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_circleExp_scaled _).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  -- endpoint values: e(k·1) = e(k) = 1 by integer periodicity; e(k·0) = 1
  have hend1 : circleExp ((k : ℝ) * (1 : ℝ)) = 1 := by
    rw [mul_one]
    exact circleExp_int k
  have hend0 : circleExp ((k : ℝ) * (0 : ℝ)) = 1 := by
    rw [mul_zero]
    exact circleExp_zero
  calc ∫ x in (0:ℝ)..1, circleExp ((k : ℝ) * x)
      = circleExp ((k : ℝ) * 1) * ((↑(2 * Real.pi * k) : ℂ) * Complex.I)⁻¹ -
          circleExp ((k : ℝ) * 0) * ((↑(2 * Real.pi * k) : ℂ) * Complex.I)⁻¹ :=
        hftc
    _ = 0 := by rw [hend1, hend0]; ring

/-- Orthogonality at zero frequency: the integral of the constant `1` over
the unit circle. -/
theorem circleOrthogonality_zero :
    ∫ x in (0:ℝ)..1, circleExp ((0 : ℝ) * x) = 1 := by
  have hconst : (fun x => circleExp ((0 : ℝ) * x)) = fun _ => (1 : ℂ) := by
    funext x
    rw [zero_mul]
    exact circleExp_zero
  rw [hconst]
  simp


/-! ## The Parseval identity

The energy of a trigonometric sum over the circle is exactly the energy of
its coefficients — finite Fourier orthogonality consumed through termwise
integration. Proved once in the shift-general form: uniform frequency shifts
do not change frequency differences, so the plain sum and the centered sum
are both instances.
-/

/-- The shifted trigonometric sum: frequencies measured relative to an
integer shift `s`. -/
noncomputable def shiftedTrigSum (a : ℕ → ℂ) (M N : ℕ) (s : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), a n * circleExp (((n - s : ℤ) : ℝ) * x)

/-- The double-sum expansion of `conj T · T` for the shifted sum — the shift
cancels in the frequency differences. -/
theorem conj_shifted_mul_shifted (a : ℕ → ℂ) (M N : ℕ) (s : ℤ) (x : ℝ) :
    (starRingEnd ℂ) (shiftedTrigSum a M N s x) * shiftedTrigSum a M N s x =
      ∑ m ∈ Finset.Ico M (M + N), ∑ n ∈ Finset.Ico M (M + N),
        (starRingEnd ℂ) (a m) * a n * circleExp (((n - m : ℤ) : ℝ) * x) := by
  unfold shiftedTrigSum
  rw [map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rw [map_mul, conj_circleExp]
  have hfreq : circleExp (-(((m - s : ℤ) : ℝ) * x)) * circleExp (((n - s : ℤ) : ℝ) * x) =
      circleExp (((n - m : ℤ) : ℝ) * x) := by
    rw [← circleExp_add]
    congr 1
    push_cast
    ring
  calc (starRingEnd ℂ) (a m) * circleExp (-(((m - s : ℤ) : ℝ) * x)) *
        (a n * circleExp (((n - s : ℤ) : ℝ) * x))
      = (starRingEnd ℂ) (a m) * a n *
          (circleExp (-(((m - s : ℤ) : ℝ) * x)) * circleExp (((n - s : ℤ) : ℝ) * x)) := by
        ring
    _ = (starRingEnd ℂ) (a m) * a n * circleExp (((n - m : ℤ) : ℝ) * x) := by
        rw [hfreq]

/-- The per-frequency integral evaluation: `1` on the diagonal, `0` off it —
the two orthogonality cases packaged. -/
theorem circleExp_integral_eval {m n : ℕ} :
    ∫ x in (0:ℝ)..1, circleExp (((n - m : ℤ) : ℝ) * x) =
      (if n = m then (1 : ℂ) else 0) := by
  by_cases h : n = m
  · rw [ite_eq_left h]
    have hz : (((n - m : ℤ) : ℝ)) = 0 := by
      have : (n : ℤ) - m = 0 := by omega
      rw [this]
      simp
    rw [hz]
    exact circleOrthogonality_zero
  · rw [ite_eq_right h]
    have hkz : (n : ℤ) - m ≠ 0 := by
      intro hz
      apply h
      have heq : (n : ℤ) = m := by omega
      exact_mod_cast heq
    exact circleOrthogonality hkz

/-- The shifted sum is continuous. -/
@[fun_prop]
theorem continuous_shiftedTrigSum (a : ℕ → ℂ) (M N : ℕ) (s : ℤ) :
    Continuous (shiftedTrigSum a M N s) := by
  unfold shiftedTrigSum
  fun_prop

/-- The coefficient energy and the complex conjugate product, termwise:
`conj z * z = (↑‖z‖)² = ↑(‖z‖²)` — the coercion-power bridge packaged. -/
theorem conj_mul_coe (z : ℂ) : (starRingEnd ℂ) z * z = ↑(‖z‖ ^ 2) := by
  calc (starRingEnd ℂ) z * z = (↑‖z‖)^2 := Complex.conj_mul' z
    _ = ↑(‖z‖ ^ 2) := (ofReal_pow _ 2).symm

/-- **The Parseval identity**, shift-general form: the circle energy of the
shifted trigonometric sum equals the coefficient energy. -/
theorem parseval_shifted (a : ℕ → ℂ) (M N : ℕ) (s : ℤ) :
    ∫ x in (0:ℝ)..1, ‖shiftedTrigSum a M N s x‖ ^ 2 =
      ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  set W := Finset.Ico M (M + N) with hW
  have htermcont : ∀ m n : ℕ, Continuous (fun x => (starRingEnd ℂ) (a m) * a n *
      circleExp (((n - m : ℤ) : ℝ) * x)) := by
    intro m n
    fun_prop
  -- the complex integral of conjT·T evaluates to the coerced energy
  have hcplx : ∫ x in (0:ℝ)..1, (starRingEnd ℂ) (shiftedTrigSum a M N s x) *
      shiftedTrigSum a M N s x = ↑(∑ n ∈ W, ‖a n‖ ^ 2) := by
    calc ∫ x in (0:ℝ)..1, (starRingEnd ℂ) (shiftedTrigSum a M N s x) *
            shiftedTrigSum a M N s x
        = ∫ x in (0:ℝ)..1, ∑ m ∈ W, ∑ n ∈ W,
            ((starRingEnd ℂ) (a m) * a n * circleExp (((n - m : ℤ) : ℝ) * x)) := by
          apply integral_congr
          intro x hx
          exact conj_shifted_mul_shifted a M N s x
      _ = ∑ m ∈ W, ∫ x in (0:ℝ)..1, ∑ n ∈ W,
            ((starRingEnd ℂ) (a m) * a n * circleExp (((n - m : ℤ) : ℝ) * x)) := by
          apply integral_finsetSum
          intro m hm
          apply Continuous.intervalIntegrable
          fun_prop
      _ = ∑ m ∈ W, ∑ n ∈ W, ∫ x in (0:ℝ)..1,
            ((starRingEnd ℂ) (a m) * a n * circleExp (((n - m : ℤ) : ℝ) * x)) := by
          apply Finset.sum_congr rfl
          intro m hm
          apply integral_finsetSum
          intro n hn
          exact (htermcont m n).intervalIntegrable 0 1
      _ = ∑ m ∈ W, ∑ n ∈ W, (starRingEnd ℂ) (a m) * a n *
            (∫ x in (0:ℝ)..1, circleExp (((n - m : ℤ) : ℝ) * x)) := by
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro n hn
          rw [integral_const_mul]
      _ = ∑ m ∈ W, ∑ n ∈ W, (starRingEnd ℂ) (a m) * a n *
            (if n = m then (1:ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro n hn
          rw [circleExp_integral_eval]
      _ = ∑ m ∈ W, (starRingEnd ℂ) (a m) * a m := by
          apply Finset.sum_congr rfl
          intro m hm
          have hvanish : ∀ n ∈ W, n ≠ m → (starRingEnd ℂ) (a m) * a n *
              (if n = m then (1:ℂ) else 0) = 0 := by
            intro n hn hne
            rw [ite_eq_right hne]
            simp
          rw [Finset.sum_eq_single_of_mem m hm hvanish]
          rw [ite_eq_left rfl]
          simp
      _ = ↑(∑ n ∈ W, ‖a n‖ ^ 2) := by
          have step : ∀ m ∈ W, (starRingEnd ℂ) (a m) * a m = ↑(‖a m‖ ^ 2) :=
            fun m _ => conj_mul_coe _
          calc ∑ m ∈ W, (starRingEnd ℂ) (a m) * a m
              = ∑ m ∈ W, ↑(‖a m‖ ^ 2) := Finset.sum_congr rfl step
            _ = ↑(∑ n ∈ W, ‖a n‖ ^ 2) := (Complex.ofReal_sum _ _).symm
  -- the real-valued bridge and extraction
  apply Complex.ofReal_injective
  calc (↑(∫ x in (0:ℝ)..1, ‖shiftedTrigSum a M N s x‖ ^ 2) : ℂ)
      = ∫ x in (0:ℝ)..1, (↑(‖shiftedTrigSum a M N s x‖ ^ 2) : ℂ) := by
        rw [intervalIntegral.integral_ofReal]
    _ = ∫ x in (0:ℝ)..1, (starRingEnd ℂ) (shiftedTrigSum a M N s x) *
          shiftedTrigSum a M N s x := by
        apply integral_congr
        intro x hx
        show (↑(‖shiftedTrigSum a M N s x‖ ^ 2) : ℂ) =
          (starRingEnd ℂ) (shiftedTrigSum a M N s x) * shiftedTrigSum a M N s x
        exact (conj_mul_coe _).symm
    _ = ↑(∑ n ∈ W, ‖a n‖ ^ 2) := hcplx


/-! ## The derivative energy: Parseval of the translated derivative -/

/-- Termwise differentiability of the translated sum — same machinery as the
plain sum, integer frequencies throughout. -/
theorem hasDerivAt_translatedTrigSum (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    HasDerivAt (translatedTrigSum a M N)
      (∑ n ∈ Finset.Ico M (M + N),
        a n * ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I) *
          circleExp ((((n - centerFreq M N : ℤ)) : ℝ) * x)) x := by
  unfold translatedTrigSum
  apply HasDerivAt.fun_sum
  intro n hn
  have hsc := hasDerivAt_circleExp_scaled (((n - centerFreq M N : ℤ)) : ℝ) x
  have hterm := hsc.const_mul (a n)
  have hreshuffle : a n * (circleExp ((((n - centerFreq M N : ℤ)) : ℝ) * x) *
      ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I)) =
      a n * ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I) *
        circleExp ((((n - centerFreq M N : ℤ)) : ℝ) * x) := by ring
  rw [← hreshuffle]
  exact hterm

/-- The derivative evaluated pointwise. -/
theorem deriv_translatedTrigSum_eq (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    deriv (translatedTrigSum a M N) x =
      ∑ n ∈ Finset.Ico M (M + N),
        a n * ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I) *
          circleExp ((((n - centerFreq M N : ℤ)) : ℝ) * x) :=
  (hasDerivAt_translatedTrigSum a M N x).deriv

/-- The derivative is itself a shifted trigonometric sum — coefficients
weighted by the frequency slopes. This is the Parseval input. -/
theorem deriv_translated_eq_shifted (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    deriv (translatedTrigSum a M N) x =
      shiftedTrigSum (fun n => a n *
        ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I))
        M N (↑(centerFreq M N)) x := by
  rw [deriv_translatedTrigSum_eq]
  rfl

/-- The slope constant's norm: `‖↑(2πk)·I‖ = |2πk|` for real `k`. -/
theorem norm_slope (k : ℝ) :
    ‖((↑(2 * Real.pi * k) : ℂ) * Complex.I)‖ = |2 * Real.pi * k| := by
  rw [norm_mul, Complex.norm_I, mul_one]
  exact RCLike.norm_ofReal (K := ℂ) _

/-- **Parseval for the translated derivative** — the exact real-valued
assembly the audit fixed: the derivative energy is `4π²` times the
frequency-squared-weighted coefficient energy. -/
theorem parseval_deriv_translated (a : ℕ → ℂ) (M N : ℕ) :
    ∫ x in (0:ℝ)..1, ‖deriv (translatedTrigSum a M N) x‖ ^ 2 =
      4 * Real.pi ^ 2 * ∑ n ∈ Finset.Ico M (M + N),
        ((((n - centerFreq M N : ℤ)) : ℝ))^2 * ‖a n‖ ^ 2 := by
  -- replace the integrand by the shifted-sum energy pointwise
  have hpts : Set.EqOn (fun x => ‖deriv (translatedTrigSum a M N) x‖ ^ 2)
      (fun x => ‖shiftedTrigSum (fun n => a n *
        ((↑(2 * Real.pi * (((n - centerFreq M N : ℤ)) : ℝ)) : ℂ) * Complex.I))
        M N (↑(centerFreq M N)) x‖ ^ 2) (Set.uIcc (0:ℝ) 1) := by
    intro x hx
    simp only []
    rw [deriv_translated_eq_shifted]
  rw [integral_congr hpts, parseval_shifted]
  -- the coefficient-energy algebra: ‖a n·slope‖² = (2π)²·freq²·‖a n‖²
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  set freq : ℝ := (((n - centerFreq M N : ℤ)) : ℝ) with hfreq
  have hcn : (‖a n * ((↑(2 * Real.pi * freq) : ℂ) * Complex.I)‖)^2 =
      ‖a n‖^2 * (2 * Real.pi * freq)^2 := by
    rw [norm_mul, mul_pow, norm_slope, sq_abs]
  calc (‖a n * ((↑(2 * Real.pi * freq) : ℂ) * Complex.I)‖)^2
      = ‖a n‖^2 * (2 * Real.pi * freq)^2 := hcn
    _ = 4 * Real.pi^2 * (freq^2 * ‖a n‖^2) := by ring


/-! ## The plain-sum instances and the frequency-energy bound -/

/-- The translated sum is the shifted sum at its own center frequency —
definitionally. -/
theorem translated_eq_shifted (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    translatedTrigSum a M N x = shiftedTrigSum a M N (↑(centerFreq M N)) x := rfl

/-- **Parseval for the translated sum** — the centering does not change the
energy, as it must not. -/
theorem parseval_translated (a : ℕ → ℂ) (M N : ℕ) :
    ∫ x in (0:ℝ)..1, ‖translatedTrigSum a M N x‖ ^ 2 =
      ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  have heq : Set.EqOn (fun x => ‖translatedTrigSum a M N x‖ ^ 2)
      (fun x => ‖shiftedTrigSum a M N (↑(centerFreq M N)) x‖ ^ 2) (Set.uIcc (0:ℝ) 1) := by
    intro x hx
    simp only []
    rw [translated_eq_shifted]
  rw [integral_congr heq]
  exact parseval_shifted a M N _

/-- **Parseval for the plain trigonometric sum** — the audit's fixed shape. -/
theorem parseval_trigSum (a : ℕ → ℂ) (M N : ℕ) :
    ∫ x in (0:ℝ)..1, ‖trigSum a M N x‖ ^ 2 =
      ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  have heq : Set.EqOn (fun x => ‖trigSum a M N x‖ ^ 2)
      (fun x => ‖translatedTrigSum a M N x‖ ^ 2) (Set.uIcc (0:ℝ) 1) := by
    intro x hx
    simp only []
    exact normsq_trigSum_eq_translated a M N x
  rw [integral_congr heq]
  exact parseval_translated a M N

/-- Every frequency deviation of the window is at most `⌊N/2⌋`, in `ℝ`. -/
theorem freq_deviation_real {M N n : ℕ} (hn : n ∈ Finset.Ico M (M + N)) :
    |((((n - centerFreq M N : ℤ)) : ℝ))| ≤ ((N / 2 : ℕ) : ℝ) := by
  have hz : |((n - centerFreq M N : ℤ))| ≤ ((N / 2 : ℕ) : ℤ) := by
    have hlo : M ≤ n := (Finset.mem_Ico.mp hn).1
    have hhi : n < M + N := (Finset.mem_Ico.mp hn).2
    unfold centerFreq
    rw [abs_le]
    constructor <;> omega
  generalize (n - centerFreq M N : ℤ) = d at hz ⊢
  rw [← Int.cast_abs]
  have h2 := (Int.cast_le (R := ℝ)).mpr hz
  rwa [Int.cast_natCast] at h2

/-- **The frequency-energy bound**: the frequency-squared-weighted energy is at
most `⌊N/2⌋²` times the plain coefficient energy. -/
theorem freq_energy_le (a : ℕ → ℂ) (M N : ℕ) :
    ∑ n ∈ Finset.Ico M (M + N), ((((n - centerFreq M N : ℤ)) : ℝ))^2 * ‖a n‖ ^ 2 ≤
      ((N / 2 : ℕ) : ℝ)^2 * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hf := freq_deviation_real (M := M) (N := N) hn
  have hsq : ((((n - centerFreq M N : ℤ)) : ℝ))^2 ≤ ((N / 2 : ℕ) : ℝ)^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rwa [sq_abs] at this
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end PsiQ2
