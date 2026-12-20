import PsiQ2.SophieGermain.DenominatorBounds
import PsiQ2.SophieGermain.SharperUpperBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sophie Germain upper bounds at free dyadic thresholds

This file packages the two-adic denominator estimate independently of the fixed
48/100 exponent used in Brief 33.  Numerical instances are given one at a time;
all rounding and error losses in the final bounds are explicit real constants.
-/

noncomputable section

open Nat hiding log
open Finset Real

namespace PsiQ2

/-- The unrestricted dyadic packaging lemma.  The inputs are exactly the
truncation level `R = 2^k` below the sieve height `z`, a quadratic lower bound
for the truncated denominator, and the sharpened divisor error from Brief 33.
No numerical constants are folded into definitions. -/
theorem piSG_le_of_denominator_bound
    (x z k : ℕ) {a : ℝ} (hk : 1 ≤ k) (hz : 2 ^ k ≤ z)
    (ha : 0 < a)
    (hD : a * (Real.log (2 ^ k : ℕ)) ^ 2 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (1 / a) * (x : ℝ) / (Real.log (2 ^ k : ℕ)) ^ 2 +
      ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log (2 ^ k : ℕ) + 1) ^ 5 := by
  have hR1 : 1 ≤ 2 ^ k := by
    have hRpos : 0 < 2 ^ k := by positivity
    omega
  have hbase := piSG_le_truncated_optimal_sharpened_error x z (2 ^ k) hR1
  have hlogpos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    apply Real.log_pos
    have htwo : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)
    norm_num at htwo ⊢
    linarith
  have hmain : (x : ℝ) /
        truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) ≤
      (1 / a) * (x : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
    have hxnonneg : 0 ≤ (x : ℝ) := by positivity
    have hquadpos : 0 < a * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by positivity
    have hmain0 := div_le_div_of_nonneg_left hxnonneg hquadpos hD
    have hrw : (x : ℝ) / (a * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2) =
        (1 / a) * (x : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
      ring
    exact hmain0.trans_eq hrw
  have hlogsq : Real.log ((((2 ^ k) ^ 2 : ℕ)) : ℝ) =
      2 * Real.log ((2 ^ k : ℕ) : ℝ) := by
    have hRposreal : 0 < ((2 ^ k : ℕ) : ℝ) := by positivity
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hlogsq] at hbase
  linarith

/-- A direct seventh-power-versus-exponential estimate.  The shift `35` is
chosen so that the induction begins at the small explicit value `80`. -/
theorem pow7_le_two_pow_sub35_of_80_le {n : ℕ} (hn : 80 ≤ n) :
    n ^ 7 ≤ 2 ^ (n - 35) := by
  have hsteppow : ∀ k : ℕ, 64 ≤ k → (k + 1) ^ 7 ≤ 2 * k ^ 7 := by
    intro k hk
    have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) ≤ k := by positivity
    have hlin : (k : ℝ) + 1 ≤ (65 / 64 : ℝ) * k := by
      nlinarith
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) hlin 7
    have hfact : ((65 / 64 : ℝ) * k) ^ 7 ≤ 2 * (k : ℝ) ^ 7 := by
      rw [mul_pow]
      have hc : ((65 / 64 : ℝ)) ^ 7 ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hkpos 7)
    have hreal : (((k + 1) ^ 7 : ℕ) : ℝ) ≤ (2 * k ^ 7 : ℕ) := by
      norm_num
      exact hpow.trans hfact
    exact_mod_cast hreal
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hpow := hsteppow k (by omega)
      calc
        (k + 1) ^ 7 ≤ 2 * k ^ 7 := hpow
        _ ≤ 2 * 2 ^ (k - 35) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ ((k + 1) - 35) := by
          have hexp : k + 1 - 35 = (k - 35) + 1 := by omega
          rw [hexp, pow_succ]
          ring

/-- The cross-multiplied dyadic error kernel.  Here `n` is an integer lower
proxy for the binary exponent margin `L - 2k`; the large explicit constant is
harmless because it is divided by `2^35` when the estimate is normalized. -/
theorem dyadic_error_kernel_aux (L k n m : ℕ) {c d : ℝ}
    (hnL : n + 2 * k ≤ L) (hn80 : 80 ≤ n) (hLn : L ≤ m * n)
    (hc : 0 < c) (hd : 0 < d)
    (hA : 2 * (k : ℝ) * Real.log 2 + 1 ≤ c * (L : ℝ))
    (hB : (((L + 1 : ℕ) : ℝ)) * Real.log 2 ≤ d * (L : ℝ)) :
    (2 : ℝ) ^ 35 * ((2 ^ (2 * k) : ℕ) : ℝ) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      (c ^ 5 * d ^ 2 * (m : ℝ) ^ 7) * ((2 ^ L : ℕ) : ℝ) := by
  have hn35 : 35 ≤ n := by omega
  have hL80 : 80 ≤ L := by omega
  have hkL : k ≤ L := by omega
  have htlt1 : Real.log 2 < 1 := log_two_lt_one
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hLreal1 : (1 : ℝ) ≤ L := by
    exact_mod_cast (by omega : 1 ≤ L)
  have hkreal : (k : ℝ) ≤ L := by exact_mod_cast hkL
  have hApos : 0 ≤ 2 * (k : ℝ) * Real.log 2 + 1 := by positivity
  have hBpos : 0 ≤ (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by positivity
  have hA5 := pow_le_pow_left₀ hApos hA 5
  have hB2 := pow_le_pow_left₀ hBpos hB 2
  have hpoly : (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      c ^ 5 * d ^ 2 * (L : ℝ) ^ 7 := by
    have hmul := mul_le_mul hA5 hB2 (pow_nonneg hBpos 2)
      (pow_nonneg (by positivity : (0 : ℝ) ≤ c * (L : ℝ)) 5)
    nlinarith
  have hL7nat : L ^ 7 ≤ (m * n) ^ 7 := Nat.pow_le_pow_left hLn 7
  have hL7real : (L : ℝ) ^ 7 ≤ (m * n : ℝ) ^ 7 := by exact_mod_cast hL7nat
  have hn7nat := pow7_le_two_pow_sub35_of_80_le hn80
  have hn7real : (n : ℝ) ^ 7 ≤ ((2 ^ (n - 35) : ℕ) : ℝ) := by
    exact_mod_cast hn7nat
  have hmposnat : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    subst m
    simp at hLn
    omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmposnat
  have hpoly2 : (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      c ^ 5 * d ^ 2 * (m : ℝ) ^ 7 * ((2 ^ (n - 35) : ℕ) : ℝ) := by
    calc
      (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
          ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
          c ^ 5 * d ^ 2 * (L : ℝ) ^ 7 := hpoly
      _ ≤ c ^ 5 * d ^ 2 * ((m : ℝ) * n) ^ 7 :=
          mul_le_mul_of_nonneg_left hL7real (by positivity)
      _ = c ^ 5 * d ^ 2 * (m : ℝ) ^ 7 * (n : ℝ) ^ 7 := by
          rw [mul_pow]
          ring
      _ ≤ c ^ 5 * d ^ 2 * (m : ℝ) ^ 7 *
          ((2 ^ (n - 35) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hn7real (by positivity)
  have hpow2k_nonneg : 0 ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left hpoly2 hpow2k_nonneg
  have hpow35_nonneg : 0 ≤ (2 : ℝ) ^ 35 := by positivity
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hpow35_nonneg
  have hpowNat : 2 ^ 35 * 2 ^ (2 * k) * 2 ^ (n - 35) ≤ 2 ^ L := by
    calc
      2 ^ 35 * 2 ^ (2 * k) * 2 ^ (n - 35)
          = 2 ^ (35 + 2 * k + (n - 35)) := by
            rw [← pow_add, ← pow_add]
      _ = 2 ^ (n + 2 * k) := by
            congr 1
            omega
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num : 0 < 2) hnL
  have hpowreal : (2 : ℝ) ^ 35 * ((2 ^ (2 * k) : ℕ) : ℝ) *
        ((2 ^ (n - 35) : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast hpowNat
  let C : ℝ := c ^ 5 * d ^ 2 * (m : ℝ) ^ 7
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hstep2' :
      (2 : ℝ) ^ 35 * ((2 ^ (2 * k) : ℕ) : ℝ) *
          (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
          ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
        C * ((2 : ℝ) ^ 35 * ((2 ^ (2 * k) : ℕ) : ℝ) *
          ((2 ^ (n - 35) : ℕ) : ℝ)) := by
    calc
      (2 : ℝ) ^ 35 * ((2 ^ (2 * k) : ℕ) : ℝ) *
          (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
          ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2
          = (2 : ℝ) ^ 35 * (((2 ^ (2 * k) : ℕ) : ℝ) *
            ((2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
              ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ 35 * (((2 ^ (2 * k) : ℕ) : ℝ) *
            (C * ((2 ^ (n - 35) : ℕ) : ℝ))) := hstep2
      _ = C * ((2 : ℝ) ^ 35 * ((2 ^ (2 * k) : ℕ) : ℝ) *
          ((2 ^ (n - 35) : ℕ) : ℝ)) := by ring
  exact hstep2'.trans (mul_le_mul_of_nonneg_left hpowreal hCnonneg)


/-- Normalize the main term by `x/(log x)^2` once a linear ratio bound for the
two logarithms is available. -/
theorem one_div_mul_main_le_of_log_ratio
    (x k : ℕ) {a r : ℝ} (hk : 1 ≤ k) (hx1 : 1 < x)
    (ha : 0 < a) (hrnonneg : 0 ≤ r)
    (hratio : Real.log x / Real.log ((2 ^ k : ℕ) : ℝ) ≤ r) :
    (1 / a) * (x : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 ≤
      (r ^ 2 / a) * (x : ℝ) / (Real.log x) ^ 2 := by
  have hxpos : 0 < (x : ℝ) := by positivity
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hRge2 : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)
  have hlogRpos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    apply Real.log_pos
    linarith
  have hrationonneg : 0 ≤ Real.log x / Real.log ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hrationonneg hratio 2
  have hcoefnonneg : 0 ≤ (1 : ℝ) / a := by positivity
  have hscaled0 := mul_le_mul_of_nonneg_left hsq hcoefnonneg
  have hscalenonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hscaled0 hscalenonneg
  calc
    (1 / a) * (x : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2
        = ((x : ℝ) / (Real.log x) ^ 2) *
          ((1 / a) * (Real.log x / Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2) := by
          field_simp [ha.ne', hlogxpos.ne', hlogRpos.ne']
    _ ≤ ((x : ℝ) / (Real.log x) ^ 2) * ((1 / a) * r ^ 2) := hscaled
    _ = (r ^ 2 / a) * (x : ℝ) / (Real.log x) ^ 2 := by
      field_simp [ha.ne', hlogxpos.ne']


/-- Convert the cross-multiplied dyadic error kernel into the normalization
`x/(log x)^2`.  The factor `(L+1)^2(log 2)^2` in the kernel is what supplies
the `(log x)^2` denominator. -/
theorem dyadic_error_component_le_of_two_pow35_kernel
    (x L k : ℕ) {C e : ℝ} (hx1 : 1 < x)
    (hxpow : 2 ^ L ≤ x)
    (hlogupper : Real.log x <
      (((L + 1 : ℕ) : ℝ)) * Real.log 2)
    (hCnonneg : 0 ≤ C)
    (hker : (2 : ℝ) ^ 35 * (((2 ^ k) ^ 2 : ℕ) : ℝ) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      C * ((2 ^ L : ℕ) : ℝ))
    (hCe : C / (2 : ℝ) ^ 35 ≤ e) :
    ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
      e * (x : ℝ) / (Real.log x) ^ 2 := by
  have hxpos : 0 < (x : ℝ) := by positivity
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have huppernonneg : 0 ≤ (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by positivity
  have hXsqle : (Real.log x) ^ 2 ≤
      ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hlogxpos) hlogupper.le 2
  have hfactnonneg : 0 ≤ (2 : ℝ) ^ 35 *
      ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hXsqle hfactnonneg
  have hxpowreal : ((2 ^ L : ℕ) : ℝ) ≤ x := by exact_mod_cast hxpow
  have hCex : C ≤ e * (2 : ℝ) ^ 35 := by
    have h35pos : 0 < (2 : ℝ) ^ 35 := by positivity
    exact (div_le_iff₀ h35pos).mp hCe
  have hcross35 : (2 : ℝ) ^ 35 *
        (((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
          (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 * (Real.log x) ^ 2) ≤
      (2 : ℝ) ^ 35 * (e * (x : ℝ)) := by
    nlinarith
  have h35pos : 0 < (2 : ℝ) ^ 35 := by positivity
  have hcross : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 * (Real.log x) ^ 2 ≤
      e * (x : ℝ) := by
    exact (mul_le_mul_iff_right₀ h35pos).mp hcross35
  rw [le_div_iff₀ (pow_pos hlogxpos 2)]
  exact hcross

/-- The additive dyadic height is dominated by the sharpened error term. -/
theorem dyadic_height_le_error_term (k : ℕ) (hk : 1 ≤ k) :
    ((2 ^ k : ℕ) : ℝ) + 1 ≤
      ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 := by
  have hR2nat : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
  have hsquarenat : 2 ^ k + 1 ≤ (2 ^ k) ^ 2 := by
    nlinarith
  have hsquare : (((2 ^ k : ℕ) : ℝ)) + 1 ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hsquarenat
  have hfactor : (1 : ℝ) ≤
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 := by
    have hlogpos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
      apply Real.log_pos
      have hR2 : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hR2nat
      linarith
    have hone : (1 : ℝ) ≤ 2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1 := by nlinarith
    exact one_le_pow₀ hone
  calc
    ((2 ^ k : ℕ) : ℝ) + 1 ≤ ((((2 ^ k) ^ 2 : ℕ) : ℝ)) := hsquare
    _ = ((((2 ^ k) ^ 2 : ℕ) : ℝ)) * 1 := by ring
    _ ≤ ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 := by
        exact mul_le_mul_of_nonneg_left hfactor (by positivity)


end PsiQ2
