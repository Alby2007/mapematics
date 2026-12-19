import PsiQ2.SophieGermain.Mertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit upper bounds for prime reciprocal sums

This file proves the upper half of the Mertens prime-reciprocal estimate with
large explicit constants.  The proof uses Abel summation together with the
explicit Chebyshev upper bound already available in mathlib.  No lower Mertens
estimate is needed here.
-/

noncomputable section

open Nat hiding log
open Finset Real MeasureTheory
open scoped Nat.Prime

namespace PsiQ2

/-- A crude but fully explicit Chebyshev upper bound, valid for every real
`x > 1`.  The constant is intentionally generous. -/
theorem primeCounting_le_eight_mul_div_log {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) ≤ 8 * x / log x := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlogpos : 0 < log x := log_pos hx
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  have hfirsteq : log 4 * x / log √x = 2 * log 4 * x / log x := by
    rw [log_sqrt hxpos.le]
    field_simp
  have hlogsqrt_le : log x ≤ 2 * √x := by
    have hspos : 0 < √x := Real.sqrt_pos_of_pos hxpos
    have hls := log_le_sub_one_of_pos hspos
    have hlogs : log x = 2 * log √x := by
      rw [log_sqrt hxpos.le]
      ring
    nlinarith
  have hmulsqrt : √x * log x ≤ 2 * x := by
    calc
      √x * log x ≤ √x * (2 * √x) :=
        mul_le_mul_of_nonneg_left hlogsqrt_le (Real.sqrt_nonneg x)
      _ = 2 * (√x) ^ 2 := by ring
      _ = 2 * x := by rw [Real.sq_sqrt hxpos.le]
  have hsqrt_le : √x ≤ 2 * x / log x := by
    rw [le_div_iff₀ hlogpos]
    exact hmulsqrt
  have hlog4le : 2 * log 4 ≤ 6 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    nlinarith
  have hfirstle : 2 * log 4 * x / log x ≤ 6 * x / log x := by
    have hcoef : 2 * log 4 * x ≤ 6 * x := by nlinarith [hxpos]
    exact div_le_div_of_nonneg_right hcoef hlogpos.le
  calc
    (π ⌊x⌋₊ : ℝ) ≤ log 4 * x / log √x + √x := hpi
    _ = 2 * log 4 * x / log x + √x := by rw [hfirsteq]
    _ ≤ 6 * x / log x + 2 * x / log x := add_le_add hfirstle hsqrt_le
    _ = 8 * x / log x := by ring

/-- The prime-counting function as a finite zero-one sum, in a form suitable
for integrability of step functions. -/
lemma primeCounting_floor_cast_eq_sum_ite (t : ℝ) :
    (π ⌊t⌋₊ : ℝ) =
      ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (if n.Prime then (1 : ℝ) else 0) := by
  rw [primeCounting, primeCounting', Nat.count_eq_card_filter_range,
    range_succ_eq_Icc_zero, ← Finset.sum_boole]

/-- Integrability of the piecewise-constant prime-counting integrand appearing
in Abel summation. -/
theorem integrableOn_primeCounting_div_sq (x : ℝ) :
    IntegrableOn (fun t => (π ⌊t⌋₊ : ℝ) / t ^ 2) (Set.Icc 2 x) volume := by
  conv => arg 1; ext t; rw [primeCounting_floor_cast_eq_sum_ite t, div_eq_mul_inv, mul_comm]
  refine integrableOn_mul_sum_Icc (m := 0)
    (c := fun n => if n.Prime then (1 : ℝ) else 0) (by simp) ?_
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have htne : t ≠ 0 := by linarith [ht.1]
  exact ContinuousAt.continuousWithinAt (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 htne)))

/-- Pointwise comparison of the Abel integrand with the explicitly integrable
kernel `8/(t log t)`. -/
theorem primeCounting_div_sq_le_eight_inv_div_log {t : ℝ} (ht : 1 < t) :
    (π ⌊t⌋₊ : ℝ) / t ^ 2 ≤ 8 * (t⁻¹ / log t) := by
  have htpos : 0 < t := zero_lt_one.trans ht
  have hp := primeCounting_le_eight_mul_div_log ht
  calc
    (π ⌊t⌋₊ : ℝ) / t ^ 2 ≤ (8 * t / log t) / t ^ 2 :=
      div_le_div_of_nonneg_right hp (sq_nonneg t)
    _ = 8 * (t⁻¹ / log t) := by
      field_simp [htpos.ne']


/-- Interval integrability of the prime-counting Abel integrand away from the
origin. -/
theorem intervalIntegrable_primeCounting_div_sq {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (π ⌊t⌋₊ : ℝ) / t ^ 2) volume a b := by
  have hI : IntegrableOn (fun t => (π ⌊t⌋₊ : ℝ) / t ^ 2) (Set.Icc a b) volume :=
    (integrableOn_primeCounting_div_sq b).mono_set (Set.Icc_subset_Icc ha le_rfl)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hI

/-- Integrability of the explicit comparison kernel `8/(t log t)`. -/
theorem integrableOn_eight_inv_div_log (a b : ℝ) (ha : 2 ≤ a) :
    IntegrableOn (fun t => (8 : ℝ) * (t⁻¹ / log t)) (Set.Icc a b) volume := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have htpos : 0 < t := by linarith [ht.1]
  have hlogpos : 0 < log t := log_pos (by linarith [ht.1])
  have hc1 : ContinuousAt (fun u : ℝ => u⁻¹) t := continuousAt_id.inv₀ htpos.ne'
  have hcl : ContinuousAt log t := continuousAt_log htpos.ne'
  have hcdiv : ContinuousAt (fun u : ℝ => u⁻¹ / log u) t := hc1.div hcl hlogpos.ne'
  exact hcdiv.const_mul 8

/-- The Abel integral is bounded by the explicit logarithmic integral. -/
theorem integral_primeCounting_div_sq_le_eight_loglog_sub {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (π ⌊t⌋₊ : ℝ) / t ^ 2) ≤
      8 * (log (log b) - log (log a)) := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := ha1.trans_le hab
  have hf : IntervalIntegrable (fun t => (π ⌊t⌋₊ : ℝ) / t ^ 2) volume a b :=
    intervalIntegrable_primeCounting_div_sq ha hab
  have hgI : IntegrableOn (fun t => (8 : ℝ) * (t⁻¹ / log t)) (Set.Icc a b) volume :=
    integrableOn_eight_inv_div_log a b ha
  have hg : IntervalIntegrable (fun t => (8 : ℝ) * (t⁻¹ / log t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hgI
  have hpoint : ∀ t ∈ Set.Icc a b,
      (π ⌊t⌋₊ : ℝ) / t ^ 2 ≤ 8 * (t⁻¹ / log t) := by
    intro t ht
    exact primeCounting_div_sq_le_eight_inv_div_log (by linarith [ht.1])
  have hmono := intervalIntegral.integral_mono_on hab hf hg hpoint
  have hexact : (∫ t in a..b, (8 : ℝ) * (t⁻¹ / log t)) =
      8 * (log (log b) - log (log a)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_div_log ha1 hb1]
  exact hmono.trans_eq hexact


/-- The upper Mertens estimate for prime reciprocals, with deliberately large
explicit constants. -/
theorem primeReciprocalSum_le_eight_log_log_add_twenty {y : ℝ} (hy : 3 ≤ y) :
    primeReciprocalSum y ≤ 8 * log (log y) + 20 := by
  have h2y : 2 ≤ y := by linarith
  have h1y : 1 < y := by linarith
  rw [primeReciprocalSum_eq_pi_div_add_integral h2y]
  have hint := integral_primeCounting_div_sq_le_eight_loglog_sub (a := 2) (b := y)
    (by norm_num) h2y
  have hp8 := primeCounting_le_eight_mul_div_log h1y
  have hypos : 0 < y := by linarith
  have hpdiv : (π ⌊y⌋₊ : ℝ) / y ≤ 8 / log y := by
    calc
      (π ⌊y⌋₊ : ℝ) / y ≤ (8 * y / log y) / y :=
        div_le_div_of_nonneg_right hp8 hypos.le
      _ = 8 / log y := by
        field_simp [hypos.ne']
  have hlog3gt1 : (1 : ℝ) < log 3 := by linarith [Real.log_three_gt_d9]
  have hlog3le : log 3 ≤ log y := log_le_log (by norm_num) hy
  have hlogyge1 : (1 : ℝ) ≤ log y := hlog3gt1.le.trans hlog3le
  have hlogypos : 0 < log y := lt_of_lt_of_le zero_lt_one hlogyge1
  have hpdiv8 : 8 / log y ≤ 8 := by
    rw [div_le_iff₀ hlogypos]
    nlinarith
  have hlog2lo : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2lt1 : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hloghalf : log ((1 / 2 : ℝ)) < log (log 2) :=
    log_lt_log (by norm_num) hlog2lo
  have hhalfexpr : log ((1 / 2 : ℝ)) = -log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, log_inv]
  have hneg : -log 2 < log (log 2) := by
    simpa [hhalfexpr] using hloghalf
  have hconst : -8 * log (log 2) ≤ 8 := by
    nlinarith [hneg, hlog2lt1]
  calc
    (π ⌊y⌋₊ : ℝ) / y + ∫ t in 2..y, (π ⌊t⌋₊ : ℝ) / t ^ 2
      ≤ 8 / log y + 8 * (log (log y) - log (log 2)) := add_le_add hpdiv hint
    _ = 8 * log (log y) + (8 / log y - 8 * log (log 2)) := by ring
    _ ≤ 8 * log (log y) + (8 + 8) := by nlinarith [hpdiv8, hconst]
    _ ≤ 8 * log (log y) + 20 := by nlinarith


/-- Abel summation localized to an interval of prime reciprocals. -/
theorem primeReciprocalSum_sub_eq_pi_sub_add_integral {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    primeReciprocalSum b - primeReciprocalSum a =
      (π ⌊b⌋₊ : ℝ) / b - (π ⌊a⌋₊ : ℝ) / a +
        ∫ t in a..b, (π ⌊t⌋₊ : ℝ) / t ^ 2 := by
  have h2b : 2 ≤ b := ha.trans hab
  rw [primeReciprocalSum_eq_pi_div_add_integral h2b,
    primeReciprocalSum_eq_pi_div_add_integral ha]
  have hf2a : IntervalIntegrable (fun t => (π ⌊t⌋₊ : ℝ) / t ^ 2) volume 2 a :=
    intervalIntegrable_primeCounting_div_sq (a := 2) (b := a) (by norm_num) ha
  have hfab : IntervalIntegrable (fun t => (π ⌊t⌋₊ : ℝ) / t ^ 2) volume a b :=
    intervalIntegrable_primeCounting_div_sq ha hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf2a hfab
  linarith

/-- The explicit interval form of the upper Mertens prime-reciprocal bound. -/
theorem primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    primeReciprocalSum b - primeReciprocalSum a ≤
      8 * log (log b / log a) + 8 / log a := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := ha1.trans_le hab
  have hformula := primeReciprocalSum_sub_eq_pi_sub_add_integral ha hab
  have hint0 := integral_primeCounting_div_sq_le_eight_loglog_sub ha hab
  have hlogapos : 0 < log a := log_pos ha1
  have hlogbpos : 0 < log b := log_pos hb1
  have hlogdiff : log (log b) - log (log a) = log (log b / log a) :=
    (log_div hlogbpos.ne' hlogapos.ne').symm
  have hint : (∫ t in a..b, (π ⌊t⌋₊ : ℝ) / t ^ 2) ≤
      8 * log (log b / log a) := by
    rwa [hlogdiff] at hint0
  have hp8 := primeCounting_le_eight_mul_div_log hb1
  have hbpos : 0 < b := by linarith
  have hpdiv : (π ⌊b⌋₊ : ℝ) / b ≤ 8 / log b := by
    calc
      (π ⌊b⌋₊ : ℝ) / b ≤ (8 * b / log b) / b :=
        div_le_div_of_nonneg_right hp8 hbpos.le
      _ = 8 / log b := by
        field_simp [hbpos.ne']
  have hpia_nonneg : 0 ≤ (π ⌊a⌋₊ : ℝ) / a := by positivity
  have hlogmono : log a ≤ log b := log_le_log (by linarith) hab
  have hdivlog : 8 / log b ≤ 8 / log a :=
    div_le_div_of_nonneg_left (by norm_num) hlogapos hlogmono
  calc
    primeReciprocalSum b - primeReciprocalSum a =
        (π ⌊b⌋₊ : ℝ) / b - (π ⌊a⌋₊ : ℝ) / a +
          ∫ t in a..b, (π ⌊t⌋₊ : ℝ) / t ^ 2 := hformula
    _ ≤ (π ⌊b⌋₊ : ℝ) / b + ∫ t in a..b, (π ⌊t⌋₊ : ℝ) / t ^ 2 := by
        nlinarith [hpia_nonneg]
    _ ≤ 8 / log b + 8 * log (log b / log a) := add_le_add hpdiv hint
    _ ≤ 8 / log a + 8 * log (log b / log a) := add_le_add hdivlog le_rfl
    _ = 8 * log (log b / log a) + 8 / log a := by ring



/-- The difference of two prime reciprocal sums is exactly the sum over the
primes in the corresponding floor-defined interval. -/
theorem primeReciprocalSum_sub_eq_sum_prime_floor_Ioc {a b : ℝ} (hab : a ≤ b) :
    primeReciprocalSum b - primeReciprocalSum a =
      ∑ p ∈ (Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p := by
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have hsplit : Finset.Ico 0 (⌊a⌋₊ + 1) ∪ Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1) =
      Finset.Ico 0 (⌊b⌋₊ + 1) := by
    exact Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)
  have hdisj : Disjoint ((Finset.Ico 0 (⌊a⌋₊ + 1)).filter Nat.Prime)
      ((Finset.Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1)).filter Nat.Prime) := by
    exact Finset.disjoint_filter_filter
      (Ico_disjoint_Ico_consecutive 0 (⌊a⌋₊ + 1) (⌊b⌋₊ + 1))
  unfold primeReciprocalSum
  rw [← range_succ_eq_Icc_zero, ← range_succ_eq_Icc_zero]
  rw [range_eq_Ico, range_eq_Ico]
  rw [← hsplit, Finset.filter_union, Finset.sum_union hdisj]
  ring


end PsiQ2
