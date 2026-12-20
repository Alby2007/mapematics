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
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      C * ((2 ^ L : ℕ) : ℝ))
    (hCe : C / (2 : ℝ) ^ 35 ≤ e) :
    ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 ≤
      e * (x : ℝ) / (Real.log x) ^ 2 := by
  have hxpos : 0 < (x : ℝ) := by positivity
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have huppernonneg : 0 ≤ (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by positivity
  have hXsqle : (Real.log x) ^ 2 ≤
      ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hlogxpos) hlogupper.le 2
  have hfactnonneg : 0 ≤ (2 : ℝ) ^ 35 *
      ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hXsqle hfactnonneg
  have hxpowreal : ((2 ^ L : ℕ) : ℝ) ≤ x := by exact_mod_cast hxpow
  have hCex : C ≤ e * (2 : ℝ) ^ 35 := by
    have h35pos : 0 < (2 : ℝ) ^ 35 := by positivity
    exact (div_le_iff₀ h35pos).mp hCe
  have hcross35 : (2 : ℝ) ^ 35 *
        (((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
          (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 * (Real.log x) ^ 2) ≤
      (2 : ℝ) ^ 35 * (e * (x : ℝ)) := by
    nlinarith
  have h35pos : 0 < (2 : ℝ) ^ 35 := by positivity
  have hcross : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 * (Real.log x) ^ 2 ≤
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

theorem sg512_log_ratio_le_1539_640 {x : ℕ} (hx : 2 ^ 512 ≤ x) :
    Real.log x /
      Real.log ((2 ^ ((21 * Nat.log 2 x) / 50) : ℕ) : ℝ) ≤
      (1539 / 640 : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (21 * L) / 50
  have hx0 : x ≠ 0 := by omega
  have hL : 512 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hlin : 640 * (L + 1) ≤ 1539 * k := by
    omega
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hXlt : Real.log x < ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  have hkpos : 0 < k := by omega
  have hktpos : 0 < (k : ℝ) * Real.log 2 := by positivity
  have hlinreal : 640 * ((L + 1 : ℕ) : ℝ) ≤ 1539 * (k : ℝ) := by
    exact_mod_cast hlin
  have hlint := mul_le_mul_of_nonneg_right hlinreal htpos.le
  have hXlin : 640 * Real.log x ≤ 1539 * (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget : Real.log x ≤ (1539 / 640 : ℝ) * ((k : ℝ) * Real.log 2) := by
    nlinarith
  change Real.log x /
      Real.log ((2 ^ k : ℕ) : ℝ) ≤ (1539 / 640 : ℝ)
  rw [log_two_pow_nat]
  rw [div_le_iff₀ hktpos]
  exact htarget


theorem sg512_denominator_ge_243_1000_log_sq (x : ℕ) (hx : 2 ^ 512 ≤ x) :
    (243 / 1000 : ℝ) *
        Real.log ((2 ^ ((21 * Nat.log 2 x) / 50) : ℕ) : ℝ) ^ 2 ≤
      truncatedSelbergDenominator
        (sgBoundingSieve x (2 ^ ((21 * Nat.log 2 x) / 50)))
        (2 ^ ((21 * Nat.log 2 x) / 50)) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (21 * L) / 50
  have hx0 : x ≠ 0 := by omega
  have hL : 512 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk32 : 32 ≤ k := by omega
  have hk215 : 215 ≤ k := by omega
  have hbase := truncatedSelbergDenominator_ge_log_sq_div_four_sub_log
    x (2 ^ k) k le_rfl hk32
  rw [log_two_pow_nat] at hbase
  have htlo := Real.log_two_gt_d9
  have hkreal : (215 : ℝ) ≤ k := by exact_mod_cast hk215
  have hktlarge : (1000 / 7 : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    nlinarith
  have hmargin : (243 / 1000 : ℝ) * ((k : ℝ) * Real.log 2) ^ 2 ≤
      ((k : ℝ) * Real.log 2) ^ 2 / 4 - (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget := hmargin.trans hbase
  change (243 / 1000 : ℝ) *
      Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤
    truncatedSelbergDenominator (sgBoundingSieve x (2 ^ k)) (2 ^ k)
  rw [log_two_pow_nat]
  exact htarget


theorem sg512_error_le_one_div_1000 (x : ℕ) (hx : 2 ^ 512 ≤ x) :
    ((((2 ^ ((21 * Nat.log 2 x) / 50)) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ ((21 * Nat.log 2 x) / 50) : ℕ) : ℝ) + 1) ^ 5 ≤
      (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (21 * L) / 50
  let n : ℕ := (4 * L) / 25
  have hx0 : x ≠ 0 := by omega
  have hL : 512 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hnL : n + 2 * k ≤ L := by omega
  have hn80 : 80 ≤ n := by omega
  have hLn : L ≤ 7 * n := by omega
  have htlt1 : Real.log 2 < 1 := log_two_lt_one
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hLreal : (512 : ℝ) ≤ L := by exact_mod_cast hL
  have hkupperNat : 50 * k ≤ 21 * L := by omega
  have hkupper : (k : ℝ) ≤ (21 / 50 : ℝ) * L := by
    have hcast : (50 : ℝ) * k ≤ 21 * (L : ℝ) := by exact_mod_cast hkupperNat
    nlinarith
  have htupper := Real.log_two_lt_d9
  have hktupper : (k : ℝ) * Real.log 2 ≤
      (21 / 50 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by
    have hknonneg : 0 ≤ (k : ℝ) := by positivity
    have hfactnonneg : 0 ≤ (21 / 50 : ℝ) * (L : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hkupper htpos.le
    have h2 := mul_le_mul_of_nonneg_left htupper.le hfactnonneg
    calc
      (k : ℝ) * Real.log 2 ≤ ((21 / 50 : ℝ) * L) * Real.log 2 := h1
      _ ≤ ((21 / 50 : ℝ) * L) * (0.6931471808 : ℝ) := h2
      _ = (21 / 50 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by ring
  have hA : 2 * (k : ℝ) * Real.log 2 + 1 ≤ (3 / 5 : ℝ) * L := by
    nlinarith
  have hB : (((L + 1 : ℕ) : ℝ)) * Real.log 2 ≤ (3 / 4 : ℝ) * L := by
    have hleftnonneg : 0 ≤ (((L + 1 : ℕ) : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htupper.le hleftnonneg
    norm_num at hmul ⊢
    nlinarith
  have hker0 := dyadic_error_kernel_aux L k n 7
    (c := (3 / 5 : ℝ)) (d := (3 / 4 : ℝ))
    hnL hn80 hLn (by norm_num) (by norm_num) hA hB
  have hRsqNat : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by
    calc
      (2 ^ k) ^ 2 = 2 ^ (k * 2) := (pow_mul 2 k 2).symm
      _ = 2 ^ (2 * k) := by congr 1; omega
  rw [← hRsqNat] at hker0
  have hCnonneg : 0 ≤ (3 / 5 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ 2 * (7 : ℝ) ^ 7 := by positivity
  have hCe : ((3 / 5 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ 2 * (7 : ℝ) ^ 7) /
      (2 : ℝ) ^ 35 ≤ 1 / 1000 := by norm_num
  have hx1 : 1 < x := by omega
  have hxpow : 2 ^ L ≤ x := by
    dsimp [L]
    exact Nat.pow_log_le_self 2 hx0
  have hlogupper : Real.log x < (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  rw [show ((21 * Nat.log 2 x) / 50) = k by rfl]
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2
  rw [log_two_pow_nat]
  have hcomp := dyadic_error_component_le_of_two_pow35_kernel x L k hx1 hxpow
    hlogupper hCnonneg hker0 hCe
  simpa [mul_assoc] using hcomp



/-- The `2^512` instance of the free-exponent packaging.  The dyadic exponent
is `21/50`; the denominator loss `1/log R` is absorbed at coefficient
`243/1000`, while both the error and the height are bounded by `1/1000` in the
standard normalization. -/
theorem piSG_le_24_of_two_pow512_le {x : ℕ} (hx : 2 ^ 512 ≤ x) :
    (piSG x : ℝ) ≤ 24 * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (21 * L) / 50
  have hx0 : x ≠ 0 := by omega
  have hL : 512 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by omega
  have hD := sg512_denominator_ge_243_1000_log_sq x hx
  have hpack := piSG_le_of_denominator_bound x (2 ^ k) k hk1 le_rfl
    (by norm_num : (0 : ℝ) < 243 / 1000) hD
  have hratio := sg512_log_ratio_le_1539_640 hx
  have hmain0 := one_div_mul_main_le_of_log_ratio x k hk1 hx1
    (by norm_num : (0 : ℝ) < 243 / 1000)
    (by norm_num : (0 : ℝ) ≤ 1539 / 640) hratio
  have hmaincoef : ((1539 / 640 : ℝ) ^ 2 / (243 / 1000 : ℝ)) ≤ 119 / 5 := by
    norm_num
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hlogxnonneg : 0 ≤ (Real.log x) ^ 2 := by positivity
  have hmaincoefx := mul_le_mul_of_nonneg_right hmaincoef hxnonneg
  have hmainupper := div_le_div_of_nonneg_right hmaincoefx hlogxnonneg
  have hmain := hmain0.trans hmainupper
  have herr := sg512_error_le_one_div_1000 x hx
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 at herr
  have hheight0 := dyadic_height_le_error_term k hk1
  have hheight : ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := hheight0.trans herr
  let S : ℝ := (x : ℝ) / (Real.log x) ^ 2
  have hmain' : 1 / (243 / 1000 : ℝ) * (x : ℝ) /
        Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (119 / 5 : ℝ) * S := by
    dsimp [S]
    convert hmain using 1 <;> ring
  have herr' : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤ (1 / 1000 : ℝ) * S := by
    dsimp [S]
    convert herr using 1 <;> ring
  have hheight' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (1 / 1000 : ℝ) * S := by
    dsimp [S]
    convert hheight using 1 <;> ring
  have hxposreal : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hSpos : 0 < S := by
    dsimp [S]
    exact div_pos hxposreal (pow_pos hlogxpos 2)
  have ht : (piSG x : ℝ) ≤ 24 * S := by nlinarith
  dsimp [S] at ht
  convert ht using 1 <;> ring
theorem sg1024_log_ratio_le_3075_1408 {x : ℕ} (hx : 2 ^ 1024 ≤ x) :
    Real.log x /
      Real.log ((2 ^ ((23 * Nat.log 2 x) / 50) : ℕ) : ℝ) ≤
      (3075 / 1408 : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (23 * L) / 50
  have hx0 : x ≠ 0 := by omega
  have hL : 1024 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hlin : 1408 * (L + 1) ≤ 3075 * k := by
    omega
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hXlt : Real.log x < ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  have hkpos : 0 < k := by omega
  have hktpos : 0 < (k : ℝ) * Real.log 2 := by positivity
  have hlinreal : 1408 * ((L + 1 : ℕ) : ℝ) ≤ 3075 * (k : ℝ) := by
    exact_mod_cast hlin
  have hlint := mul_le_mul_of_nonneg_right hlinreal htpos.le
  have hXlin : 1408 * Real.log x ≤ 3075 * (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget : Real.log x ≤ (3075 / 1408 : ℝ) * ((k : ℝ) * Real.log 2) := by
    nlinarith
  change Real.log x /
      Real.log ((2 ^ k : ℕ) : ℝ) ≤ (3075 / 1408 : ℝ)
  rw [log_two_pow_nat]
  rw [div_le_iff₀ hktpos]
  exact htarget


theorem sg1024_denominator_ge_245_1000_log_sq (x : ℕ) (hx : 2 ^ 1024 ≤ x) :
    (245 / 1000 : ℝ) *
        Real.log ((2 ^ ((23 * Nat.log 2 x) / 50) : ℕ) : ℝ) ^ 2 ≤
      truncatedSelbergDenominator
        (sgBoundingSieve x (2 ^ ((23 * Nat.log 2 x) / 50)))
        (2 ^ ((23 * Nat.log 2 x) / 50)) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (23 * L) / 50
  have hx0 : x ≠ 0 := by omega
  have hL : 1024 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk32 : 32 ≤ k := by omega
  have hk289 : 289 ≤ k := by omega
  have hbase := truncatedSelbergDenominator_ge_log_sq_div_four_sub_log
    x (2 ^ k) k le_rfl hk32
  rw [log_two_pow_nat] at hbase
  have htlo := Real.log_two_gt_d9
  have hkreal : (289 : ℝ) ≤ k := by exact_mod_cast hk289
  have hktlarge : (200 : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    nlinarith
  have hmargin : (245 / 1000 : ℝ) * ((k : ℝ) * Real.log 2) ^ 2 ≤
      ((k : ℝ) * Real.log 2) ^ 2 / 4 - (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget := hmargin.trans hbase
  change (245 / 1000 : ℝ) *
      Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤
    truncatedSelbergDenominator (sgBoundingSieve x (2 ^ k)) (2 ^ k)
  rw [log_two_pow_nat]
  exact htarget


theorem sg1024_error_le_one_div_1000 (x : ℕ) (hx : 2 ^ 1024 ≤ x) :
    ((((2 ^ ((23 * Nat.log 2 x) / 50)) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ ((23 * Nat.log 2 x) / 50) : ℕ) : ℝ) + 1) ^ 5 ≤
      (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (23 * L) / 50
  let n : ℕ := (2 * L) / 25
  have hx0 : x ≠ 0 := by omega
  have hL : 1024 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hnL : n + 2 * k ≤ L := by omega
  have hn80 : 80 ≤ n := by omega
  have hLn : L ≤ 13 * n := by omega
  have htlt1 : Real.log 2 < 1 := log_two_lt_one
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hLreal : (1024 : ℝ) ≤ L := by exact_mod_cast hL
  have hkupperNat : 50 * k ≤ 23 * L := by omega
  have hkupper : (k : ℝ) ≤ (23 / 50 : ℝ) * L := by
    have hcast : (50 : ℝ) * k ≤ 23 * (L : ℝ) := by exact_mod_cast hkupperNat
    nlinarith
  have htupper := Real.log_two_lt_d9
  have hktupper : (k : ℝ) * Real.log 2 ≤
      (23 / 50 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by
    have hknonneg : 0 ≤ (k : ℝ) := by positivity
    have hfactnonneg : 0 ≤ (23 / 50 : ℝ) * (L : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hkupper htpos.le
    have h2 := mul_le_mul_of_nonneg_left htupper.le hfactnonneg
    calc
      (k : ℝ) * Real.log 2 ≤ ((23 / 50 : ℝ) * L) * Real.log 2 := h1
      _ ≤ ((23 / 50 : ℝ) * L) * (0.6931471808 : ℝ) := h2
      _ = (23 / 50 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by ring
  have hA : 2 * (k : ℝ) * Real.log 2 + 1 ≤ (2 / 3 : ℝ) * L := by
    nlinarith
  have hB : (((L + 1 : ℕ) : ℝ)) * Real.log 2 ≤ (3 / 4 : ℝ) * L := by
    have hleftnonneg : 0 ≤ (((L + 1 : ℕ) : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htupper.le hleftnonneg
    norm_num at hmul ⊢
    nlinarith
  have hker0 := dyadic_error_kernel_aux L k n 13
    (c := (2 / 3 : ℝ)) (d := (3 / 4 : ℝ))
    hnL hn80 hLn (by norm_num) (by norm_num) hA hB
  have hRsqNat : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by
    calc
      (2 ^ k) ^ 2 = 2 ^ (k * 2) := (pow_mul 2 k 2).symm
      _ = 2 ^ (2 * k) := by congr 1; omega
  rw [← hRsqNat] at hker0
  have hCnonneg : 0 ≤ (2 / 3 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ 2 * (13 : ℝ) ^ 7 := by positivity
  have hCe : ((2 / 3 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ 2 * (13 : ℝ) ^ 7) /
      (2 : ℝ) ^ 35 ≤ 1 / 1000 := by norm_num
  have hx1 : 1 < x := by omega
  have hxpow : 2 ^ L ≤ x := by
    dsimp [L]
    exact Nat.pow_log_le_self 2 hx0
  have hlogupper : Real.log x < (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  rw [show ((23 * Nat.log 2 x) / 50) = k by rfl]
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2
  rw [log_two_pow_nat]
  have hcomp := dyadic_error_component_le_of_two_pow35_kernel x L k hx1 hxpow
    hlogupper hCnonneg hker0 hCe
  simpa [mul_assoc] using hcomp



/-- The `2^1024` instance.  The larger level permits dyadic exponent `23/50`;
after the same error and height padding the normalized constant is below `20`. -/
theorem piSG_le_20_of_two_pow1024_le {x : ℕ} (hx : 2 ^ 1024 ≤ x) :
    (piSG x : ℝ) ≤ 20 * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (23 * L) / 50
  have hx0 : x ≠ 0 := by omega
  have hL : 1024 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by omega
  have hD := sg1024_denominator_ge_245_1000_log_sq x hx
  have hpack := piSG_le_of_denominator_bound x (2 ^ k) k hk1 le_rfl
    (by norm_num : (0 : ℝ) < 245 / 1000) hD
  have hratio := sg1024_log_ratio_le_3075_1408 hx
  have hmain0 := one_div_mul_main_le_of_log_ratio x k hk1 hx1
    (by norm_num : (0 : ℝ) < 245 / 1000)
    (by norm_num : (0 : ℝ) ≤ 3075 / 1408) hratio
  have hmaincoef : ((3075 / 1408 : ℝ) ^ 2 / (245 / 1000 : ℝ)) ≤ 39 / 2 := by
    norm_num
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hlogxnonneg : 0 ≤ (Real.log x) ^ 2 := by positivity
  have hmaincoefx := mul_le_mul_of_nonneg_right hmaincoef hxnonneg
  have hmainupper := div_le_div_of_nonneg_right hmaincoefx hlogxnonneg
  have hmain := hmain0.trans hmainupper
  have herr := sg1024_error_le_one_div_1000 x hx
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 at herr
  have hheight0 := dyadic_height_le_error_term k hk1
  have hheight : ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (1 / 1000 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := hheight0.trans herr
  let S : ℝ := (x : ℝ) / (Real.log x) ^ 2
  have hmain' : 1 / (245 / 1000 : ℝ) * (x : ℝ) /
        Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (39 / 2 : ℝ) * S := by
    dsimp [S]
    convert hmain using 1 <;> ring
  have herr' : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤ (1 / 1000 : ℝ) * S := by
    dsimp [S]
    convert herr using 1 <;> ring
  have hheight' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (1 / 1000 : ℝ) * S := by
    dsimp [S]
    convert hheight using 1 <;> ring
  have hxposreal : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hSpos : 0 < S := by
    dsimp [S]
    exact div_pos hxposreal (pow_pos hlogxpos 2)
  have ht : (piSG x : ℝ) ≤ 20 * S := by nlinarith
  dsimp [S] at ht
  convert ht using 1 <;> ring

/-- A scale-invariant seventh-power exponential bound.  Unlike the shifted
version used at high thresholds, this form remains useful when the binary
exponent margin is only a few dozen bits. -/
theorem pow7_le_mul_two_pow_of_base {n₀ n : ℕ} {q : ℝ}
    (hn₀11 : 11 ≤ n₀) (hq : 0 ≤ q)
    (hbase : (n₀ : ℝ) ^ 7 ≤ q * (2 ^ n₀ : ℝ)) (hn : n₀ ≤ n) :
    (n : ℝ) ^ 7 ≤ q * (2 ^ n : ℝ) := by
  have hsteppow : ∀ k : ℕ, 11 ≤ k →
      ((k + 1 : ℝ)) ^ 7 ≤ 2 * (k : ℝ) ^ 7 := by
    intro k hk
    have hk11 : (11 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) ≤ k := by positivity
    have hlin : (k : ℝ) + 1 ≤ (12 / 11 : ℝ) * k := by nlinarith
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) hlin 7
    have hfact : ((12 / 11 : ℝ) * k) ^ 7 ≤ 2 * (k : ℝ) ^ 7 := by
      rw [mul_pow]
      have hc : ((12 / 11 : ℝ)) ^ 7 ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hkpos 7)
    exact hpow.trans hfact
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
      have hpowstep := hsteppow k (by omega)
      calc
        ((k + 1 : ℕ) : ℝ) ^ 7 = ((k : ℝ) + 1) ^ 7 := by norm_num
        _ ≤ 2 * (k : ℝ) ^ 7 := hpowstep
        _ ≤ 2 * (q * (2 ^ k : ℝ)) := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)
        _ = q * (2 ^ (k + 1) : ℝ) := by
          rw [pow_succ]
          ring

/-- The unshifted dyadic error kernel.  The real factor `q` records the small
pre-exponential loss in `n^7 ≤ q·2^n`; it becomes tiny at larger thresholds.
The real factor `M` is a tight upper ratio for `L/n`. -/
theorem dyadic_error_kernel_mul_aux (L k n : ℕ) {M q c d : ℝ}
    (hnL : n + 2 * k ≤ L) (hnpos : 0 < n)
    (hLn : (L : ℝ) ≤ M * n) (hM : 0 < M) (hq : 0 ≤ q)
    (hpow : (n : ℝ) ^ 7 ≤ q * (2 ^ n : ℝ))
    (hc : 0 < c) (hd : 0 < d)
    (hA : 2 * (k : ℝ) * Real.log 2 + 1 ≤ c * (L : ℝ))
    (hB : (((L + 1 : ℕ) : ℝ)) * Real.log 2 ≤ d * (L : ℝ)) :
    ((2 ^ (2 * k) : ℕ) : ℝ) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      (q * c ^ 5 * d ^ 2 * M ^ 7) * ((2 ^ L : ℕ) : ℝ) := by
  have hLpos : 0 < L := by omega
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
  have hLnonneg : 0 ≤ (L : ℝ) := by positivity
  have hL7real : (L : ℝ) ^ 7 ≤ (M * n : ℝ) ^ 7 :=
    pow_le_pow_left₀ hLnonneg hLn 7
  have hpoly2 : (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      c ^ 5 * d ^ 2 * M ^ 7 * (q * (2 ^ n : ℝ)) := by
    calc
      (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
          ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
          c ^ 5 * d ^ 2 * (L : ℝ) ^ 7 := hpoly
      _ ≤ c ^ 5 * d ^ 2 * (M * n : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_left hL7real (by positivity)
      _ = c ^ 5 * d ^ 2 * M ^ 7 * (n : ℝ) ^ 7 := by
          rw [mul_pow]
          ring
      _ ≤ c ^ 5 * d ^ 2 * M ^ 7 * (q * (2 ^ n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpow2k_nonneg : 0 ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpoly2 hpow2k_nonneg
  have hpowNat : 2 ^ (2 * k) * 2 ^ n ≤ 2 ^ L := by
    calc
      2 ^ (2 * k) * 2 ^ n = 2 ^ (2 * k + n) := by rw [← pow_add]
      _ = 2 ^ (n + 2 * k) := by congr 1; omega
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num : 0 < 2) hnL
  have hpowreal0 : ((2 ^ (2 * k) : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤
      ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hpowNat
  have hcastn : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_num
  have hpowreal : ((2 ^ (2 * k) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      ((2 ^ L : ℕ) : ℝ) := by
    rwa [hcastn] at hpowreal0
  have hmul2 : ((2 ^ (2 * k) : ℕ) : ℝ) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      q * (c ^ 5 * d ^ 2 * M ^ 7) *
        (((2 ^ (2 * k) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
    calc
      ((2 ^ (2 * k) : ℕ) : ℝ) *
          (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
          ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2
          = ((2 ^ (2 * k) : ℕ) : ℝ) *
            ((2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
              ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2) := by ring
      _ ≤ ((2 ^ (2 * k) : ℕ) : ℝ) *
            ((c ^ 5 * d ^ 2 * M ^ 7) * (q * (2 ^ n : ℝ))) := hmul
      _ = q * (c ^ 5 * d ^ 2 * M ^ 7) *
          (((2 ^ (2 * k) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
          ring
  have hqCnonneg : 0 ≤ q * (c ^ 5 * d ^ 2 * M ^ 7) := by positivity
  simpa [mul_assoc] using
    hmul2.trans (mul_le_mul_of_nonneg_left hpowreal hqCnonneg)

/-- Normalize the unshifted kernel by `x/(log x)^2`. -/
theorem dyadic_error_component_le_of_mul_kernel
    (x L k : ℕ) {C e : ℝ} (hx1 : 1 < x)
    (hxpow : 2 ^ L ≤ x)
    (hlogupper : Real.log x < (((L + 1 : ℕ) : ℝ)) * Real.log 2)
    (hCnonneg : 0 ≤ C)
    (hker : (((2 ^ k) ^ 2 : ℕ) : ℝ) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 *
        ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 ≤
      C * ((2 ^ L : ℕ) : ℝ))
    (hCe : C ≤ e) :
    ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 ≤
      e * (x : ℝ) / (Real.log x) ^ 2 := by
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hXsqle : (Real.log x) ^ 2 ≤
      ((((L + 1 : ℕ) : ℝ)) * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hlogxpos) hlogupper.le 2
  have hfactnonneg : 0 ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) *
      (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hXsqle hfactnonneg
  have hxpowreal : ((2 ^ L : ℕ) : ℝ) ≤ x := by exact_mod_cast hxpow
  have henonneg : 0 ≤ e := hCnonneg.trans hCe
  have hCex : C * ((2 ^ L : ℕ) : ℝ) ≤ e * (x : ℝ) := by
    calc
      C * ((2 ^ L : ℕ) : ℝ) ≤ e * ((2 ^ L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hCe (by positivity)
      _ ≤ e * (x : ℝ) :=
        mul_le_mul_of_nonneg_left hxpowreal henonneg
  have hcross : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * (k : ℝ) * Real.log 2 + 1) ^ 5 * (Real.log x) ^ 2 ≤
      e * (x : ℝ) := by
    nlinarith
  rw [le_div_iff₀ (pow_pos hlogxpos 2)]
  exact hcross

theorem sg256_log_ratio_le_51_20 {x : ℕ} (hx : 2 ^ 256 ≤ x) :
    Real.log x /
      Real.log ((2 ^ ((51 * Nat.log 2 x) / 128) : ℕ) : ℝ) ≤
      (51 / 20 : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (51 * L) / 128
  have hx0 : x ≠ 0 := by omega
  have hL : 256 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hlin : 20 * (L + 1) ≤ 51 * k := by
    omega
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hXlt : Real.log x < ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  have hkpos : 0 < k := by omega
  have hktpos : 0 < (k : ℝ) * Real.log 2 := by positivity
  have hlinreal : 20 * ((L + 1 : ℕ) : ℝ) ≤ 51 * (k : ℝ) := by
    exact_mod_cast hlin
  have hlint := mul_le_mul_of_nonneg_right hlinreal htpos.le
  have hXlin : 20 * Real.log x ≤ 51 * (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget : Real.log x ≤ (51 / 20 : ℝ) * ((k : ℝ) * Real.log 2) := by
    nlinarith
  change Real.log x /
      Real.log ((2 ^ k : ℕ) : ℝ) ≤ (51 / 20 : ℝ)
  rw [log_two_pow_nat]
  rw [div_le_iff₀ hktpos]
  exact htarget


theorem sg256_denominator_ge_235_1000_log_sq (x : ℕ) (hx : 2 ^ 256 ≤ x) :
    (235 / 1000 : ℝ) *
        Real.log ((2 ^ ((51 * Nat.log 2 x) / 128) : ℕ) : ℝ) ^ 2 ≤
      truncatedSelbergDenominator
        (sgBoundingSieve x (2 ^ ((51 * Nat.log 2 x) / 128)))
        (2 ^ ((51 * Nat.log 2 x) / 128)) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (51 * L) / 128
  have hx0 : x ≠ 0 := by omega
  have hL : 256 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk32 : 32 ≤ k := by omega
  have hk102 : 102 ≤ k := by omega
  have hbase := truncatedSelbergDenominator_ge_log_sq_div_four_sub_log
    x (2 ^ k) k le_rfl hk32
  rw [log_two_pow_nat] at hbase
  have htlo := Real.log_two_gt_d9
  have hkreal : (102 : ℝ) ≤ k := by exact_mod_cast hk102
  have hktlarge : (200 / 3 : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    nlinarith
  have hmargin : (235 / 1000 : ℝ) * ((k : ℝ) * Real.log 2) ^ 2 ≤
      ((k : ℝ) * Real.log 2) ^ 2 / 4 - (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget := hmargin.trans hbase
  change (235 / 1000 : ℝ) *
      Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤
    truncatedSelbergDenominator (sgBoundingSieve x (2 ^ k)) (2 ^ k)
  rw [log_two_pow_nat]
  exact htarget


theorem sg256_error_le_one (x : ℕ) (hx : 2 ^ 256 ≤ x) :
    ((((2 ^ ((51 * Nat.log 2 x) / 128)) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ ((51 * Nat.log 2 x) / 128) : ℕ) : ℝ) + 1) ^ 5 ≤
      (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (51 * L) / 128
  let n : ℕ := (13 * L) / 64
  have hx0 : x ≠ 0 := by omega
  have hL : 256 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hnL : n + 2 * k ≤ L := by omega
  have hnpos : 0 < n := by omega
  have hn52 : 52 ≤ n := by omega
  have hLnNat : L ≤ 5 * n := by omega
  have hLn : (L : ℝ) ≤ (5 : ℝ) * n := by exact_mod_cast hLnNat
  have htlt1 : Real.log 2 < 1 := log_two_lt_one
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hLreal : (256 : ℝ) ≤ L := by exact_mod_cast hL
  have hkupperNat : 128 * k ≤ 51 * L := by omega
  have hkupper : (k : ℝ) ≤ (51 / 128 : ℝ) * L := by
    have hcast : (128 : ℝ) * k ≤ 51 * (L : ℝ) := by exact_mod_cast hkupperNat
    nlinarith
  have htupper := Real.log_two_lt_d9
  have hktupper : (k : ℝ) * Real.log 2 ≤
      (51 / 128 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by
    have hfactnonneg : 0 ≤ (51 / 128 : ℝ) * (L : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hkupper htpos.le
    have h2 := mul_le_mul_of_nonneg_left htupper.le hfactnonneg
    calc
      (k : ℝ) * Real.log 2 ≤ ((51 / 128 : ℝ) * L) * Real.log 2 := h1
      _ ≤ ((51 / 128 : ℝ) * L) * (0.6931471808 : ℝ) := h2
      _ = (51 / 128 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by ring
  have hA : 2 * (k : ℝ) * Real.log 2 + 1 ≤ (14 / 25 : ℝ) * L := by
    nlinarith
  have hB : (((L + 1 : ℕ) : ℝ)) * Real.log 2 ≤ (7 / 10 : ℝ) * L := by
    have hleftnonneg : 0 ≤ (((L + 1 : ℕ) : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htupper.le hleftnonneg
    norm_num at hmul ⊢
    nlinarith
  have hbase : (52 : ℝ) ^ 7 ≤ (1 / 4000 : ℝ) * (2 ^ 52 : ℝ) := by norm_num
  have hpow := pow7_le_mul_two_pow_of_base (n₀ := 52) (n := n)
    (q := (1 / 4000 : ℝ)) (by norm_num) (by norm_num) hbase hn52
  have hker0 := dyadic_error_kernel_mul_aux L k n
    (M := (5 : ℝ)) (q := (1 / 4000 : ℝ))
    (c := (14 / 25 : ℝ)) (d := (7 / 10 : ℝ))
    hnL hnpos hLn (by norm_num) (by norm_num) hpow
    (by norm_num) (by norm_num) hA hB
  have hRsqNat : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by
    calc
      (2 ^ k) ^ 2 = 2 ^ (k * 2) := (pow_mul 2 k 2).symm
      _ = 2 ^ (2 * k) := by congr 1; omega
  rw [← hRsqNat] at hker0
  have hCnonneg : 0 ≤ (1 / 4000 : ℝ) * (14 / 25 : ℝ) ^ 5 *
      (7 / 10 : ℝ) ^ 2 * (5 : ℝ) ^ 7 := by positivity
  have hCe : (1 / 4000 : ℝ) * (14 / 25 : ℝ) ^ 5 *
      (7 / 10 : ℝ) ^ 2 * (5 : ℝ) ^ 7 ≤ 1 := by norm_num
  have hx1 : 1 < x := by omega
  have hxpow : 2 ^ L ≤ x := by
    dsimp [L]
    exact Nat.pow_log_le_self 2 hx0
  have hlogupper : Real.log x < (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  rw [show ((51 * Nat.log 2 x) / 128) = k by rfl]
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2
  rw [log_two_pow_nat]
  have hcomp := dyadic_error_component_le_of_mul_kernel x L k hx1 hxpow
    hlogupper hCnonneg hker0 hCe
  simpa [mul_assoc] using hcomp



/-- The `2^256` instance of the existing linear-loss denominator bound. -/
theorem piSG_le_30_of_two_pow256_le {x : ℕ} (hx : 2 ^ 256 ≤ x) :
    (piSG x : ℝ) ≤ 30 * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (51 * L) / 128
  have hx0 : x ≠ 0 := by omega
  have hL : 256 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by omega
  have hD := sg256_denominator_ge_235_1000_log_sq x hx
  have hpack := piSG_le_of_denominator_bound x (2 ^ k) k hk1 le_rfl
    (by norm_num : (0 : ℝ) < 235 / 1000) hD
  have hratio := sg256_log_ratio_le_51_20 hx
  have hmain0 := one_div_mul_main_le_of_log_ratio x k hk1 hx1
    (by norm_num : (0 : ℝ) < 235 / 1000)
    (by norm_num : (0 : ℝ) ≤ 51 / 20) hratio
  have hmaincoef : ((51 / 20 : ℝ) ^ 2 / (235 / 1000 : ℝ)) ≤ 28 := by
    norm_num
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hlogxnonneg : 0 ≤ (Real.log x) ^ 2 := by positivity
  have hmaincoefx := mul_le_mul_of_nonneg_right hmaincoef hxnonneg
  have hmainupper := div_le_div_of_nonneg_right hmaincoefx hlogxnonneg
  have hmain := hmain0.trans hmainupper
  have herr := sg256_error_le_one x hx
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 at herr
  have hheight0 := dyadic_height_le_error_term k hk1
  have hheight : ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := hheight0.trans herr
  let S : ℝ := (x : ℝ) / (Real.log x) ^ 2
  have hmain' : 1 / (235 / 1000 : ℝ) * (x : ℝ) /
        Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (28 : ℝ) * S := by
    dsimp [S]
    convert hmain using 1 <;> ring
  have herr' : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤ (1 : ℝ) * S := by
    dsimp [S]
    convert herr using 1 <;> ring
  have hheight' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (1 : ℝ) * S := by
    dsimp [S]
    convert hheight using 1 <;> ring
  have hxposreal : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hSpos : 0 < S := by
    dsimp [S]
    exact div_pos hxposreal (pow_pos hlogxpos 2)
  have ht : (piSG x : ℝ) ≤ 30 * S := by nlinarith
  dsimp [S] at ht
  convert ht using 1 <;> ring
theorem sg160_log_ratio_le_29_10 {x : ℕ} (hx : 2 ^ 160 ≤ x) :
    Real.log x /
      Real.log ((2 ^ ((57 * Nat.log 2 x) / 160) : ℕ) : ℝ) ≤
      (29 / 10 : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hlin : 10 * (L + 1) ≤ 29 * k := by
    omega
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hXlt : Real.log x < ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  have hkpos : 0 < k := by omega
  have hktpos : 0 < (k : ℝ) * Real.log 2 := by positivity
  have hlinreal : 10 * ((L + 1 : ℕ) : ℝ) ≤ 29 * (k : ℝ) := by
    exact_mod_cast hlin
  have hlint := mul_le_mul_of_nonneg_right hlinreal htpos.le
  have hXlin : 10 * Real.log x ≤ 29 * (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget : Real.log x ≤ (29 / 10 : ℝ) * ((k : ℝ) * Real.log 2) := by
    nlinarith
  change Real.log x /
      Real.log ((2 ^ k : ℕ) : ℝ) ≤ (29 / 10 : ℝ)
  rw [log_two_pow_nat]
  rw [div_le_iff₀ hktpos]
  exact htarget


theorem sg160_denominator_ge_224_1000_log_sq (x : ℕ) (hx : 2 ^ 160 ≤ x) :
    (224 / 1000 : ℝ) *
        Real.log ((2 ^ ((57 * Nat.log 2 x) / 160) : ℕ) : ℝ) ^ 2 ≤
      truncatedSelbergDenominator
        (sgBoundingSieve x (2 ^ ((57 * Nat.log 2 x) / 160)))
        (2 ^ ((57 * Nat.log 2 x) / 160)) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk32 : 32 ≤ k := by omega
  have hk57 : 57 ≤ k := by omega
  have hbase := truncatedSelbergDenominator_ge_log_sq_div_four_sub_log
    x (2 ^ k) k le_rfl hk32
  rw [log_two_pow_nat] at hbase
  have htlo := Real.log_two_gt_d9
  have hkreal : (57 : ℝ) ≤ k := by exact_mod_cast hk57
  have hktlarge : (500 / 13 : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    nlinarith
  have hmargin : (224 / 1000 : ℝ) * ((k : ℝ) * Real.log 2) ^ 2 ≤
      ((k : ℝ) * Real.log 2) ^ 2 / 4 - (k : ℝ) * Real.log 2 := by
    nlinarith
  have htarget := hmargin.trans hbase
  change (224 / 1000 : ℝ) *
      Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤
    truncatedSelbergDenominator (sgBoundingSieve x (2 ^ k)) (2 ^ k)
  rw [log_two_pow_nat]
  exact htarget


theorem sg160_error_le_one (x : ℕ) (hx : 2 ^ 160 ≤ x) :
    ((((2 ^ ((57 * Nat.log 2 x) / 160)) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ ((57 * Nat.log 2 x) / 160) : ℕ) : ℝ) + 1) ^ 5 ≤
      (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  let n : ℕ := (23 * L) / 80
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hnL : n + 2 * k ≤ L := by omega
  have hnpos : 0 < n := by omega
  have hn46 : 46 ≤ n := by omega
  have hLnNat : 5 * L ≤ 18 * n := by omega
  have hLn : (L : ℝ) ≤ (18 / 5 : ℝ) * n := by
    have hcast : (5 : ℝ) * L ≤ 18 * (n : ℝ) := by exact_mod_cast hLnNat
    nlinarith
  have htlt1 : Real.log 2 < 1 := log_two_lt_one
  have htpos : 0 < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    norm_num at hgt ⊢
    linarith
  have hLreal : (160 : ℝ) ≤ L := by exact_mod_cast hL
  have hkupperNat : 160 * k ≤ 57 * L := by omega
  have hkupper : (k : ℝ) ≤ (57 / 160 : ℝ) * L := by
    have hcast : (160 : ℝ) * k ≤ 57 * (L : ℝ) := by exact_mod_cast hkupperNat
    nlinarith
  have htupper := Real.log_two_lt_d9
  have hktupper : (k : ℝ) * Real.log 2 ≤
      (57 / 160 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by
    have hfactnonneg : 0 ≤ (57 / 160 : ℝ) * (L : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hkupper htpos.le
    have h2 := mul_le_mul_of_nonneg_left htupper.le hfactnonneg
    calc
      (k : ℝ) * Real.log 2 ≤ ((57 / 160 : ℝ) * L) * Real.log 2 := h1
      _ ≤ ((57 / 160 : ℝ) * L) * (0.6931471808 : ℝ) := h2
      _ = (57 / 160 : ℝ) * (L : ℝ) * (0.6931471808 : ℝ) := by ring
  have hA : 2 * (k : ℝ) * Real.log 2 + 1 ≤ (501 / 1000 : ℝ) * L := by
    nlinarith
  have hB : (((L + 1 : ℕ) : ℝ)) * Real.log 2 ≤ (698 / 1000 : ℝ) * L := by
    have hleftnonneg : 0 ≤ (((L + 1 : ℕ) : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htupper.le hleftnonneg
    norm_num at hmul ⊢
    nlinarith
  have hbase : (46 : ℝ) ^ 7 ≤ (1 / 150 : ℝ) * (2 ^ 46 : ℝ) := by norm_num
  have hpow := pow7_le_mul_two_pow_of_base (n₀ := 46) (n := n)
    (q := (1 / 150 : ℝ)) (by norm_num) (by norm_num) hbase hn46
  have hker0 := dyadic_error_kernel_mul_aux L k n
    (M := (18 / 5 : ℝ)) (q := (1 / 150 : ℝ))
    (c := (501 / 1000 : ℝ)) (d := (698 / 1000 : ℝ))
    hnL hnpos hLn (by norm_num) (by norm_num) hpow
    (by norm_num) (by norm_num) hA hB
  have hRsqNat : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by
    calc
      (2 ^ k) ^ 2 = 2 ^ (k * 2) := (pow_mul 2 k 2).symm
      _ = 2 ^ (2 * k) := by congr 1; omega
  rw [← hRsqNat] at hker0
  have hCnonneg : 0 ≤ (1 / 150 : ℝ) * (501 / 1000 : ℝ) ^ 5 *
      (698 / 1000 : ℝ) ^ 2 * (18 / 5 : ℝ) ^ 7 := by positivity
  have hCe : (1 / 150 : ℝ) * (501 / 1000 : ℝ) ^ 5 *
      (698 / 1000 : ℝ) ^ 2 * (18 / 5 : ℝ) ^ 7 ≤ 1 := by norm_num
  have hx1 : 1 < x := by omega
  have hxpow : 2 ^ L ≤ x := by
    dsimp [L]
    exact Nat.pow_log_le_self 2 hx0
  have hlogupper : Real.log x < (((L + 1 : ℕ) : ℝ)) * Real.log 2 := by
    dsimp [L]
    exact log_x_lt_natLog_succ_mul_log_two x hx0
  rw [show ((57 * Nat.log 2 x) / 160) = k by rfl]
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2
  rw [log_two_pow_nat]
  have hcomp := dyadic_error_component_le_of_mul_kernel x L k hx1 hxpow
    hlogupper hCnonneg hker0 hCe
  simpa [mul_assoc] using hcomp



/-- The `2^160` instance of the existing linear-loss denominator bound. -/
theorem piSG_le_40_of_two_pow160_le {x : ℕ} (hx : 2 ^ 160 ≤ x) :
    (piSG x : ℝ) ≤ 40 * (x : ℝ) / (Real.log x) ^ 2 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (57 * L) / 160
  have hx0 : x ≠ 0 := by omega
  have hL : 160 ≤ L := by
    dsimp [L]
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by omega
  have hD := sg160_denominator_ge_224_1000_log_sq x hx
  have hpack := piSG_le_of_denominator_bound x (2 ^ k) k hk1 le_rfl
    (by norm_num : (0 : ℝ) < 224 / 1000) hD
  have hratio := sg160_log_ratio_le_29_10 hx
  have hmain0 := one_div_mul_main_le_of_log_ratio x k hk1 hx1
    (by norm_num : (0 : ℝ) < 224 / 1000)
    (by norm_num : (0 : ℝ) ≤ 29 / 10) hratio
  have hmaincoef : ((29 / 10 : ℝ) ^ 2 / (224 / 1000 : ℝ)) ≤ 38 := by
    norm_num
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hlogxnonneg : 0 ≤ (Real.log x) ^ 2 := by positivity
  have hmaincoefx := mul_le_mul_of_nonneg_right hmaincoef hxnonneg
  have hmainupper := div_le_div_of_nonneg_right hmaincoefx hlogxnonneg
  have hmain := hmain0.trans hmainupper
  have herr := sg160_error_le_one x hx
  change ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
      (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
    (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 at herr
  have hheight0 := dyadic_height_le_error_term k hk1
  have hheight : ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (1 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := hheight0.trans herr
  let S : ℝ := (x : ℝ) / (Real.log x) ^ 2
  have hmain' : 1 / (224 / 1000 : ℝ) * (x : ℝ) /
        Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (38 : ℝ) * S := by
    dsimp [S]
    convert hmain using 1 <;> ring
  have herr' : ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤ (1 : ℝ) * S := by
    dsimp [S]
    convert herr using 1 <;> ring
  have hheight' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (1 : ℝ) * S := by
    dsimp [S]
    convert hheight using 1 <;> ring
  have hxposreal : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hSpos : 0 < S := by
    dsimp [S]
    exact div_pos hxposreal (pow_pos hlogxpos 2)
  have ht : (piSG x : ℝ) ≤ 40 * S := by nlinarith
  dsimp [S] at ht
  convert ht using 1 <;> ring

end PsiQ2
