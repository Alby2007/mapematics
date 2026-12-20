/-
# The closed form of the family denominator bound

Brief 42, Step 3.  Composes the four-term family bound
`truncatedSelbergDenominator_ge_family` with the proved coprime-to-6 estimate
`cop6TauSum_ge_log_sq_div_eighteen_add_linear` (chained through
`sum_cop6_tau_div_le_sgHCop6Sum`) into a closed form

```
(log 2^k)^2 / 3 + famC1 · log 2^k + famC0 - famCorr k ≤ D(2^k)
```

valid for `k ≥ 7` (when all four floored arguments are at least 11).  The
shifts are `log 2` once, `log 3` twice and `log 6` twice, so the linear
coefficient picks up `6·t1 - (log 2 + 2 log 3 + 2 log 6)/9`, and the floors
`⌊R/3⌋`, `⌊R/6⌋` enter through the exponentially small correction
`famCorr k`.  Upper-bound work only.
-/
import PsiQ2.SophieGermain.FamilyBound
import Mathlib.Tactic

open Finset Real Filter

namespace PsiQ2

noncomputable section

/-! ## The cop6 coefficients and the family closed-form constants -/

/-- The linear coefficient of the proved coprime-to-6 divisor-sum estimate,
kept explicit as in `cop6TauSum_ge_log_sq_div_eighteen_add_linear`. -/
noncomputable def cop6lin : ℝ :=
  2 / 5 - (Real.log 7 + Real.log 11) / 18 + 3 / 20

/-- The constant term of the proved coprime-to-6 divisor-sum estimate. -/
noncomputable def cop6con : ℝ :=
  ((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 36 - Real.log 5 / 15 + 81 / 400

/-- The linear coefficient of the family closed form: six copies of the cop6
linear term minus the shift sum `(log 2 + 2 log 3 + 2 log 6)/9`. -/
noncomputable def famC1 : ℝ :=
  6 * cop6lin - (Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6) / 9

/-- The constant term of the family closed form. -/
noncomputable def famC0 : ℝ :=
  6 * cop6con +
    ((Real.log 2) ^ 2 + 2 * (Real.log 3) ^ 2 + 2 * (Real.log 6) ^ 2) / 18 -
    cop6lin * (Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6)

/-- The exponentially small floor correction of the family closed form.
The floors `⌊2^k/3⌋` and `⌊2^k/6⌋` lose at most `4·2^{-k}` and `10·2^{-k}`
in the log arguments, and the loss in the quadratic form is the
log-derivative factor `(k log 2)/9 + cop6lin` times those shortfalls, weighted
by the coefficients `2` and `2`: total weight `2·4 + 2·10 = 28`. -/
noncomputable def famCorr (k : ℕ) : ℝ :=
  28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * Real.log 2) / 9 + cop6lin)

/-- The packaged coprime-to-6 `sgH` lower bound: the divisor-sum estimate of
`cop6TauSum_ge_log_sq_div_eighteen_add_linear` chained through the pointwise
comparison `sum_cop6_tau_div_le_sgHCop6Sum`.  Valid for `N ≥ 11`. -/
theorem sgHCop6Sum_ge_log_sq_linear (N : ℕ) (hN : 11 ≤ N) :
    (Real.log N) ^ 2 / 18 + cop6lin * Real.log N + cop6con ≤ sgHCop6Sum N := by
  have h1 := cop6TauSum_ge_log_sq_div_eighteen_add_linear hN
  have h2 := sum_cop6_tau_div_le_sgHCop6Sum N
  exact h1.trans h2

/-! ## The floor-analysis plumbing -/

/-- The lower convexity bound `log(1 - x) ≥ -x/(1 - x)` for `0 < x < 1`,
from `log_le_sub_one_of_pos` applied at `1/(1 - x)`. -/
theorem log_one_sub_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hle := log_le_sub_one_of_pos (show 0 < 1 / (1 - x) by positivity)
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp
    ring
  rw [show (1 : ℝ) / (1 - x) = (1 - x)⁻¹ by rw [one_div]] at hle
  rw [Real.log_inv] at hle
  rw [heq] at hle
  have hconv : -x / (1 - x) = -(x / (1 - x)) := neg_div (1 - x) x
  rw [hconv]
  linarith

/-- Real-cast floor fact for the division by three:
`⌊2^k/3⌋ ≥ (2^k - 2)/3` as reals. -/
theorem cast_two_pow_div_three_floor (k : ℕ) (hk : 1 ≤ k) :
    ((2 : ℝ) ^ k - 2) / 3 ≤ ((2 ^ k / 3 : ℕ) : ℝ) := by
  have hdiv : 3 * (2 ^ k / 3) ≥ 2 ^ k - 2 := by
    have hdivmod := Nat.div_add_mod (2 ^ k) 3
    have hmod := Nat.mod_lt (2 ^ k) (by norm_num : 0 < 3)
    omega
  have h2le : 2 ≤ 2 ^ k := by
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    norm_num at h1
    exact h1
  have hcastsub : ((2 ^ k - 2 : ℕ) : ℝ) = (2 : ℝ) ^ k - 2 := by
    rw [Nat.cast_sub h2le]
    norm_num
  have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
  have hcast : (3 : ℝ) * ((2 ^ k / 3 : ℕ) : ℝ) ≥ (2 : ℝ) ^ k - 2 := by
    have hcc : ((3 * (2 ^ k / 3) : ℕ) : ℝ) ≥ ((2 ^ k - 2 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_mul, hcastsub] at hcc
    have h3c : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3c] at hcc
    exact hcc
  linarith

/-- Real-cast floor fact for the division by six:
`⌊2^k/6⌋ ≥ (2^k - 5)/6` as reals. -/
theorem cast_two_pow_div_six_floor (k : ℕ) (hk : 3 ≤ k) :
    ((2 : ℝ) ^ k - 5) / 6 ≤ ((2 ^ k / 6 : ℕ) : ℝ) := by
  have hdiv : 6 * (2 ^ k / 6) ≥ 2 ^ k - 5 := by
    have hdivmod := Nat.div_add_mod (2 ^ k) 6
    have hmod := Nat.mod_lt (2 ^ k) (by norm_num : 0 < 6)
    omega
  have h2le : 5 ≤ 2 ^ k := by
    have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h1
    omega
  have hcastsub : ((2 ^ k - 5 : ℕ) : ℝ) = (2 : ℝ) ^ k - 5 := by
    rw [Nat.cast_sub h2le]
    norm_num
  have hcast : (6 : ℝ) * ((2 ^ k / 6 : ℕ) : ℝ) ≥ (2 : ℝ) ^ k - 5 := by
    have hcc : ((6 * (2 ^ k / 6) : ℕ) : ℝ) ≥ ((2 ^ k - 5 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_mul, hcastsub] at hcc
    have h6c : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6c] at hcc
    exact hcc
  linarith


/-- The log of the floored division by three, with the crude floor correction
`4·2^{-k}`: since `⌊2^k/3⌋ ≥ (2^k - 2)/3`, the log shortfall against the exact
shift `log 3` is at most `(2/2^k)/(1 - 2/2^k) ≤ 4/2^k` for `2^k ≥ 128`. -/
theorem log_two_pow_div_three_ge (k : ℕ) (hk : 7 ≤ k) :
    (k : ℝ) * Real.log 2 - Real.log 3 - 4 * (1 / 2 : ℝ) ^ k ≤
      Real.log ((2 ^ k / 3 : ℕ) : ℝ) := by
  set R : ℝ := (2 : ℝ) ^ k with hRdef
  have hRpos : 0 < R := by positivity
  have hR128 : (128 : ℝ) ≤ R := by
    have h1 : 128 ≤ 2 ^ k := by
      have hh : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at hh
      exact hh
    have h2 : (128 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [hpowcast] at h2
    exact h2
  have hk1 : 1 ≤ k := by omega
  have hfloor := cast_two_pow_div_three_floor k hk1
  have hRm2pos : (0 : ℝ) < R - 2 := by linarith
  have hargpos : (0 : ℝ) < (R - 2) / 3 := by positivity
  have hfloorpos : (0 : ℝ) < ((2 ^ k / 3 : ℕ) : ℝ) := by
    linarith [hfloor, hargpos]
  have hlogmono : Real.log ((R - 2) / 3) ≤ Real.log ((2 ^ k / 3 : ℕ) : ℝ) :=
    Real.log_le_log hargpos hfloor
  have hlogdiv3 : Real.log ((R - 2) / 3) = Real.log (R - 2) - Real.log 3 :=
    Real.log_div (ne_of_gt hRm2pos) (by norm_num)
  have hfactored : R - 2 = R * (1 - 2 / R) := by
    field_simp
  have hx0 : 0 < 2 / R := by positivity
  have hx1 : 2 / R < 1 := by
    rw [div_lt_one hRpos]
    linarith
  have hlogRm2 : Real.log (R - 2) = Real.log R + Real.log (1 - 2 / R) := by
    rw [hfactored, Real.log_mul (ne_of_gt hRpos) (ne_of_gt (by positivity : (0:ℝ) < 1 - 2 / R))]
  have h1mx := log_one_sub_ge hx0 hx1
  have hxsmall : 2 / R ≤ 1 / 2 := by
    have h1 : (2 : ℝ) / R ≤ 2 / 128 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR128
    have h2 : (2 : ℝ) / 128 = 1 / 64 := by norm_num
    rw [h2] at h1
    linarith
  have hinvb : 1 / (1 - 2 / R) ≤ 2 := by
    have h1m : (1 : ℝ) / 2 ≤ 1 - 2 / R := by linarith
    have hpos1 : (0 : ℝ) < 1 / 2 := by norm_num
    have h2 := one_div_le_one_div_of_le hpos1 h1m
    have h3 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [h3] at h2
    exact h2
  have hxbound : (2 / R) / (1 - 2 / R) ≤ (2 / R) * 2 := by
    rw [one_div] at hinvb
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinvb (le_of_lt hx0)
  have hlogR : Real.log R = (k : ℝ) * Real.log 2 := by
    have h1 := log_two_pow_nat k
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [hpowcast] at h1
    exact h1
  have hRinv : (1 : ℝ) / R = (1 / 2) ^ k := by
    rw [hRdef]
    rw [div_pow, one_pow]
  have h2bound : (2 / R) / (1 - 2 / R) ≤ 4 * (1 / 2 : ℝ) ^ k := by
    have hh : (2 / R) * 2 = 4 * (1 / R) := by ring
    have h3 : (4 : ℝ) * (1 / R) = 4 * (1 / 2) ^ k := by rw [hRinv]
    calc (2 / R) / (1 - 2 / R) ≤ (2 / R) * 2 := hxbound
      _ = 4 * (1 / R) := hh
      _ = 4 * (1 / 2) ^ k := h3
  have h1' : -((2 / R) / (1 - 2 / R)) ≤ Real.log (1 - 2 / R) := by
    rw [← neg_div]
    exact h1mx
  have hcombined : Real.log R + Real.log (1 - 2 / R) - Real.log 3 ≥
      (k : ℝ) * Real.log 2 - Real.log 3 - 4 * (1 / 2 : ℝ) ^ k := by
    rw [hlogR]
    linarith [h1', h2bound]
  calc (k : ℝ) * Real.log 2 - Real.log 3 - 4 * (1 / 2 : ℝ) ^ k
      ≤ Real.log R + Real.log (1 - 2 / R) - Real.log 3 := hcombined
    _ = Real.log (R - 2) - Real.log 3 := by rw [hlogRm2]
    _ = Real.log ((R - 2) / 3) := by rw [hlogdiv3]
    _ ≤ Real.log ((2 ^ k / 3 : ℕ) : ℝ) := hlogmono

/-- The log of the floored division by six, with the crude floor correction
`10·2^{-k}`: `⌊2^k/6⌋ ≥ (2^k - 5)/6`, and the shortfall is at most
`(5/2^k)/(1 - 5/2^k) ≤ 10/2^k` for `2^k ≥ 128`. -/
theorem log_two_pow_div_six_ge (k : ℕ) (hk : 7 ≤ k) :
    (k : ℝ) * Real.log 2 - Real.log 6 - 10 * (1 / 2 : ℝ) ^ k ≤
      Real.log ((2 ^ k / 6 : ℕ) : ℝ) := by
  set R : ℝ := (2 : ℝ) ^ k with hRdef
  have hRpos : 0 < R := by positivity
  have hR128 : (128 : ℝ) ≤ R := by
    have h1 : 128 ≤ 2 ^ k := by
      have hh : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at hh
      exact hh
    have h2 : (128 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [hpowcast] at h2
    exact h2
  have hk3 : 3 ≤ k := by omega
  have hfloor := cast_two_pow_div_six_floor k hk3
  have hRm5pos : (0 : ℝ) < R - 5 := by linarith
  have hargpos : (0 : ℝ) < (R - 5) / 6 := by positivity
  have hfloorpos : (0 : ℝ) < ((2 ^ k / 6 : ℕ) : ℝ) := by
    linarith [hfloor, hargpos]
  have hlogmono : Real.log ((R - 5) / 6) ≤ Real.log ((2 ^ k / 6 : ℕ) : ℝ) :=
    Real.log_le_log hargpos hfloor
  have hlogdiv6 : Real.log ((R - 5) / 6) = Real.log (R - 5) - Real.log 6 :=
    Real.log_div (ne_of_gt hRm5pos) (by norm_num)
  have hfactored : R - 5 = R * (1 - 5 / R) := by
    field_simp
  have hx0 : 0 < 5 / R := by positivity
  have hx1 : 5 / R < 1 := by
    rw [div_lt_one hRpos]
    linarith
  have hlogRm5 : Real.log (R - 5) = Real.log R + Real.log (1 - 5 / R) := by
    rw [hfactored, Real.log_mul (ne_of_gt hRpos) (ne_of_gt (by positivity : (0:ℝ) < 1 - 5 / R))]
  have h1mx := log_one_sub_ge hx0 hx1
  have hxsmall : 5 / R ≤ 1 / 2 := by
    have h1 : (5 : ℝ) / R ≤ 5 / 128 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR128
    have h2 : (5 : ℝ) / 128 ≤ 1 / 2 := by norm_num
    linarith
  have hinvb : 1 / (1 - 5 / R) ≤ 2 := by
    have h1m : (1 : ℝ) / 2 ≤ 1 - 5 / R := by linarith
    have hpos1 : (0 : ℝ) < 1 / 2 := by norm_num
    have h2 := one_div_le_one_div_of_le hpos1 h1m
    have h3 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [h3] at h2
    exact h2
  have hxbound : (5 / R) / (1 - 5 / R) ≤ (5 / R) * 2 := by
    rw [one_div] at hinvb
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinvb (le_of_lt hx0)
  have hlogR : Real.log R = (k : ℝ) * Real.log 2 := by
    have h1 := log_two_pow_nat k
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [hpowcast] at h1
    exact h1
  have hRinv : (1 : ℝ) / R = (1 / 2) ^ k := by
    rw [hRdef]
    rw [div_pow, one_pow]
  have h2bound : (5 / R) / (1 - 5 / R) ≤ 10 * (1 / 2 : ℝ) ^ k := by
    have hh : (5 / R) * 2 = 10 * (1 / R) := by ring
    have h3 : (10 : ℝ) * (1 / R) = 10 * (1 / 2) ^ k := by rw [hRinv]
    calc (5 / R) / (1 - 5 / R) ≤ (5 / R) * 2 := hxbound
      _ = 10 * (1 / R) := hh
      _ = 10 * (1 / 2) ^ k := h3
  have h1' : -((5 / R) / (1 - 5 / R)) ≤ Real.log (1 - 5 / R) := by
    rw [← neg_div]
    exact h1mx
  have hcombined : Real.log R + Real.log (1 - 5 / R) - Real.log 6 ≥
      (k : ℝ) * Real.log 2 - Real.log 6 - 10 * (1 / 2 : ℝ) ^ k := by
    rw [hlogR]
    linarith [h1', h2bound]
  calc (k : ℝ) * Real.log 2 - Real.log 6 - 10 * (1 / 2 : ℝ) ^ k
      ≤ Real.log R + Real.log (1 - 5 / R) - Real.log 6 := hcombined
    _ = Real.log (R - 5) - Real.log 6 := by rw [hlogRm5]
    _ = Real.log ((R - 5) / 6) := by rw [hlogdiv6]
    _ ≤ Real.log ((2 ^ k / 6 : ℕ) : ℝ) := hlogmono

/-- The division by two is exact: `log ⌊2^k/2⌋ = k log 2 - log 2`. -/
theorem log_two_pow_div_two_eq (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((2 ^ k / 2 : ℕ) : ℝ) = (k : ℝ) * Real.log 2 - Real.log 2 := by
  have hdiv : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have h := Nat.pow_div hk (x := 2) (by norm_num)
    simpa using h
  rw [hdiv]
  have h1 := log_two_pow_nat (k - 1)
  rw [h1]
  have hexp : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hexp]
  ring

/-- The upper monotonicity fact for the floored division by three:
`⌊2^k/3⌋ ≤ 2^k/3` as reals, so its log is at most the exact shift. -/
theorem log_two_pow_div_three_le (k : ℕ) (hk : 7 ≤ k) :
    Real.log ((2 ^ k / 3 : ℕ) : ℝ) ≤ (k : ℝ) * Real.log 2 - Real.log 3 := by
  set R : ℝ := (2 : ℝ) ^ k with hRdef
  have hRpos : 0 < R := by positivity
  have hdivle : (3 : ℕ) * (2 ^ k / 3) ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) 3
  have hcast : (3 : ℝ) * ((2 ^ k / 3 : ℕ) : ℝ) ≤ R := by
    have hcc : ((3 * (2 ^ k / 3) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hdivle
    rw [Nat.cast_mul] at hcc
    have h3c : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [h3c, hpowcast] at hcc
    exact hcc
  have hfloorle : ((2 ^ k / 3 : ℕ) : ℝ) ≤ R / 3 := by linarith
  have hnatpos : 0 < 2 ^ k / 3 := by
    have h128 : 128 ≤ 2 ^ k := by
      have hh : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at hh
      exact hh
    have h1 : 2 ^ k / 3 ≥ 128 / 3 := Nat.div_le_div_right h128
    omega
  have hpos : (0 : ℝ) < ((2 ^ k / 3 : ℕ) : ℝ) := by exact_mod_cast hnatpos
  have hlogmono : Real.log ((2 ^ k / 3 : ℕ) : ℝ) ≤ Real.log (R / 3) :=
    Real.log_le_log hpos hfloorle
  have hlogdiv : Real.log (R / 3) = Real.log R - Real.log 3 :=
    Real.log_div (ne_of_gt hRpos) (by norm_num)
  have hlogR : Real.log R = (k : ℝ) * Real.log 2 := by
    have h1 := log_two_pow_nat k
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [hpowcast] at h1
    exact h1
  rw [hlogR] at hlogdiv
  rw [← hlogdiv]
  exact hlogmono

/-- The upper monotonicity fact for the floored division by six. -/
theorem log_two_pow_div_six_le (k : ℕ) (hk : 7 ≤ k) :
    Real.log ((2 ^ k / 6 : ℕ) : ℝ) ≤ (k : ℝ) * Real.log 2 - Real.log 6 := by
  set R : ℝ := (2 : ℝ) ^ k with hRdef
  have hRpos : 0 < R := by positivity
  have hdivle : (6 : ℕ) * (2 ^ k / 6) ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) 6
  have hcast : (6 : ℝ) * ((2 ^ k / 6 : ℕ) : ℝ) ≤ R := by
    have hcc : ((6 * (2 ^ k / 6) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hdivle
    rw [Nat.cast_mul] at hcc
    have h6c : ((6 : ℕ) : ℝ) = 6 := by norm_num
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [h6c, hpowcast] at hcc
    exact hcc
  have hfloorle : ((2 ^ k / 6 : ℕ) : ℝ) ≤ R / 6 := by linarith
  have hnatpos : 0 < 2 ^ k / 6 := by
    have h128 : 128 ≤ 2 ^ k := by
      have hh : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at hh
      exact hh
    have h1 : 2 ^ k / 6 ≥ 128 / 6 := Nat.div_le_div_right h128
    omega
  have hpos : (0 : ℝ) < ((2 ^ k / 6 : ℕ) : ℝ) := by exact_mod_cast hnatpos
  have hlogmono : Real.log ((2 ^ k / 6 : ℕ) : ℝ) ≤ Real.log (R / 6) :=
    Real.log_le_log hpos hfloorle
  have hlogdiv : Real.log (R / 6) = Real.log R - Real.log 6 :=
    Real.log_div (ne_of_gt hRpos) (by norm_num)
  have hlogR : Real.log R = (k : ℝ) * Real.log 2 := by
    have h1 := log_two_pow_nat k
    have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
    rw [hpowcast] at h1
    exact h1
  rw [hlogR] at hlogdiv
  rw [← hlogdiv]
  exact hlogmono


/-! ## Positivity of the coefficients -/

/-- The linear coefficient of the coprime-to-6 estimate is positive:
`cop6lin = 11/20 - (log 7 + log 11)/18`, bounded with the project's tight
decimal bounds on `log 7` and `log 11`. -/
theorem cop6lin_pos : 0 < cop6lin := by
  have h7 := log_seven_lt_d4
  have h11 := log_eleven_lt_d4
  unfold cop6lin
  linarith

/-- Lower decimal bound on the cop6 linear coefficient. -/
theorem cop6lin_gt : (0.3086 : ℝ) < cop6lin := by
  have h7 := log_seven_lt_d4
  have h11 := log_eleven_lt_d4
  unfold cop6lin
  linarith

/-- Upper decimal bound on the cop6 linear coefficient. -/
theorem cop6lin_lt : cop6lin < (0.3088 : ℝ) := by
  have h7 := log_seven_gt_d4
  have h11 := log_eleven_gt_d4
  unfold cop6lin
  linarith

/-- Lower decimal bound on the cop6 constant term. -/
theorem cop6con_gt : (0.3600 : ℝ) < cop6con := by
  have h7l := log_seven_gt_d4
  have h7u := log_seven_lt_d4
  have h11l := log_eleven_gt_d4
  have h11u := log_eleven_lt_d4
  have h5u := log_five_lt_d4
  unfold cop6con
  nlinarith

/-- Upper decimal bound on the cop6 constant term. -/
theorem cop6con_lt : cop6con < (0.3602 : ℝ) := by
  have h7l := log_seven_gt_d4
  have h7u := log_seven_lt_d4
  have h11l := log_eleven_gt_d4
  have h11u := log_eleven_lt_d4
  have h5l := log_five_gt_d4
  unfold cop6con
  nlinarith

/-- Lower decimal bound on the family linear coefficient, from the tight
decimal bounds on `log 2, log 3` (mathlib) and `log 7, log 11` (project). -/
theorem famC1_gt : (1.1322 : ℝ) < famC1 := by
  have hcop := cop6lin_gt
  have hl2u : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl3u : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  have hlog6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  unfold famC1
  linarith

/-- Lower decimal bound on the family constant term.  The product
`cop6lin · (log 2 + 2 log 3 + 2 log 6)` is bounded above by multiplying the
separate upper bounds, both factors being positive. -/
theorem famC0_gt : (0.678 : ℝ) < famC0 := by
  have hcconl := cop6con_gt
  have hcop1u := cop6lin_lt
  have hcop1pos := cop6lin_pos
  have hl2l : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2u : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl3l : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl3u : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  have hlog6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  have hS1pos : 0 < Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6 := by linarith
  have hS1hi : Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6 <
      (0.6931471808 : ℝ) + 2 * 1.0986122888 + 2 * (0.6931471808 + 1.0986122888) := by
    linarith
  have hprodhi : cop6lin * (Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6) <
      0.3088 * ((0.6931471808 : ℝ) + 2 * 1.0986122888 + 2 * (0.6931471808 + 1.0986122888)) := by
    have h1 : cop6lin * (Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6) ≤
        0.3088 * (Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6) :=
      mul_le_mul_of_nonneg_right (le_of_lt hcop1u) (le_of_lt hS1pos)
    have h2 : 0.3088 * (Real.log 2 + 2 * Real.log 3 + 2 * Real.log 6) <
        0.3088 * ((0.6931471808 : ℝ) + 2 * 1.0986122888 + 2 * (0.6931471808 + 1.0986122888)) :=
      mul_lt_mul_of_pos_left hS1hi (by norm_num)
    exact lt_of_le_of_lt h1 h2
  have hl6l : (0.6931471803 + 1.0986122885 : ℝ) < Real.log 6 := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog6pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hsq2 : (0.6931471803 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by
    have h1 : (0:ℝ) ≤ 0.6931471803 := by norm_num
    exact pow_le_pow_left₀ h1 (le_of_lt hl2l) 2
  have hsq3 : (1.0986122885 : ℝ) ^ 2 ≤ (Real.log 3) ^ 2 := by
    have h1 : (0:ℝ) ≤ 1.0986122885 := by norm_num
    exact pow_le_pow_left₀ h1 (le_of_lt hl3l) 2
  have hsq6 : (0.6931471803 + 1.0986122885 : ℝ) ^ 2 ≤ (Real.log 6) ^ 2 := by
    have h1 : (0:ℝ) ≤ 0.6931471803 + 1.0986122885 := by norm_num
    exact pow_le_pow_left₀ h1 (le_of_lt hl6l) 2
  unfold famC0
  nlinarith [hprodhi, hsq2, hsq3, hsq6]

/-- The log derivative factor is nonnegative. -/
theorem logDerivFactor_nonneg (k : ℕ) :
    0 ≤ ((k : ℝ) * Real.log 2) / 9 + cop6lin := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcop := cop6lin_pos
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith

/-! ## The perturbation wrapper -/

/-- The cop6 quadratic-plus-linear form evaluated at a perturbed log argument:
if `log N ∈ [u - δ, u]` with `δ, u` nonnegative, the value at `log N` is at
least the exact-shift value at `u` minus `δ` times the slope bound `L/9 +
cop6lin`, where `L` upper-bounds `u`. -/
theorem cop6T_lower_of_log_mem (N : ℕ) (u L δ : ℝ)
    (hlogle : Real.log ((N : ℕ) : ℝ) ≤ u) (hlogge : u - δ ≤ Real.log ((N : ℕ) : ℝ))
    (hlogN0 : 0 ≤ Real.log ((N : ℕ) : ℝ)) (huL : u ≤ L)
    (hd0 : 0 ≤ δ) (hu0 : 0 ≤ u) (hLf : 0 ≤ L / 9 + cop6lin) :
    u ^ 2 / 18 + cop6lin * u + cop6con - δ * (L / 9 + cop6lin) ≤
      (Real.log ((N : ℕ) : ℝ)) ^ 2 / 18 + cop6lin * Real.log ((N : ℕ) : ℝ) +
        cop6con := by
  set t := Real.log ((N : ℕ) : ℝ)
  have hcop := cop6lin_pos
  have hid : (u ^ 2 / 18 + cop6lin * u) - (t ^ 2 / 18 + cop6lin * t) =
      (u - t) * ((t + u) / 18 + cop6lin) := by ring
  have hdtle : u - t ≤ δ := by linarith
  have hfpos : 0 ≤ (t + u) / 18 + cop6lin := by nlinarith
  have hfle : (t + u) / 18 + cop6lin ≤ u / 9 + cop6lin := by linarith
  have hstep1 : (u - t) * ((t + u) / 18 + cop6lin) ≤ δ * ((t + u) / 18 + cop6lin) :=
    mul_le_mul_of_nonneg_right hdtle hfpos
  have hstep2 : δ * ((t + u) / 18 + cop6lin) ≤ δ * (u / 9 + cop6lin) :=
    mul_le_mul_of_nonneg_left hfle hd0
  have hstep3 : δ * (u / 9 + cop6lin) ≤ δ * (L / 9 + cop6lin) := by
    have h1 : u / 9 + cop6lin ≤ L / 9 + cop6lin := by linarith
    exact mul_le_mul_of_nonneg_left h1 hd0
  have hloss : (u ^ 2 / 18 + cop6lin * u) - (t ^ 2 / 18 + cop6lin * t) ≤
      δ * (L / 9 + cop6lin) := by
    rw [hid]
    exact hstep1.trans (hstep2.trans hstep3)
  linarith

/-! ## The main assembly -/

/-- The closed form of the family denominator bound: for `k ≥ 7` and `2^k ≤ z`,

```
(log 2^k)^2 / 3 + famC1 · log 2^k + famC0 - famCorr k ≤ D(2^k)
```

where the coefficients are the explicit logarithmic expressions `famC1`,
`famC0` and the floor correction decays like `28·2^{-k}` times the slope
factor.  This is the Step 3 acceptance theorem of brief 42. -/
theorem truncatedSelbergDenominator_ge_family_closed (x z k : ℕ) (hz : 2 ^ k ≤ z)
    (hk : 7 ≤ k) :
    (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 / 3 + famC1 * Real.log ((2 ^ k : ℕ) : ℝ) +
        famC0 - famCorr k ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) := by
  have hfam := truncatedSelbergDenominator_ge_family x z k hz
  have h128 : 128 ≤ 2 ^ k := by
    have hh : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    norm_num at hh
    exact hh
  have hge1 : 11 ≤ 2 ^ k := by omega
  have hge2 : 11 ≤ 2 ^ k / 2 := by
    have h1 : 2 ^ k / 2 ≥ 2 ^ 7 / 2 := Nat.div_le_div_right h128
    omega
  have hge3 : 11 ≤ 2 ^ k / 3 := by
    have h1 : 2 ^ k / 3 ≥ 2 ^ 7 / 3 := Nat.div_le_div_right h128
    omega
  have hge4 : 11 ≤ 2 ^ k / 6 := by
    have h1 : 2 ^ k / 6 ≥ 2 ^ 7 / 6 := Nat.div_le_div_right h128
    omega
  have hc1 := sgHCop6Sum_ge_log_sq_linear (2 ^ k) hge1
  have hc2 := sgHCop6Sum_ge_log_sq_linear (2 ^ k / 2) hge2
  have hc3 := sgHCop6Sum_ge_log_sq_linear (2 ^ k / 3) hge3
  have hc4 := sgHCop6Sum_ge_log_sq_linear (2 ^ k / 6) hge4
  have hk1 : 1 ≤ k := by omega
  -- the logs
  have hlogR : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 :=
    log_two_pow_nat k
  have hlog2v : Real.log ((2 ^ k / 2 : ℕ) : ℝ) = (k : ℝ) * Real.log 2 - Real.log 2 :=
    log_two_pow_div_two_eq k hk1
  have ht3le := log_two_pow_div_three_le k hk
  have ht3ge := log_two_pow_div_three_ge k hk
  have ht6le := log_two_pow_div_six_le k hk
  have ht6ge := log_two_pow_div_six_ge k hk
  set L := (k : ℝ) * Real.log 2 with hLdef
  set t1 := cop6lin with ht1def
  -- positivity inputs
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog3lt : Real.log 3 < 2 * Real.log 2 := by
    have h1 : Real.log 3 < Real.log 4 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    linarith
  have hlog6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  have hlog6lt : Real.log 6 < 3 * Real.log 2 := by linarith [hlog3lt]
  have hk7r : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hLge : 7 * Real.log 2 ≤ L := by
    have h1 : (7 : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hk7r (le_of_lt hlog2pos)
    exact h1
  have hu3pos : 0 ≤ L - Real.log 3 := by nlinarith [hLge, hlog3lt, hlog2lt, hlog2pos]
  have hu6pos : 0 ≤ L - Real.log 6 := by nlinarith [hLge, hlog6lt, hlog2lt, hlog2pos]
  have hu3L : L - Real.log 3 ≤ L := by
    have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hu6L : L - Real.log 6 ≤ L := by
    have hlog6pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
    linarith
  have hLf : 0 ≤ L / 9 + cop6lin := by
    have h1 := logDerivFactor_nonneg k
    have h2 : (k : ℝ) * Real.log 2 / 9 + cop6lin = L / 9 + cop6lin := by ring
    rw [h2] at h1
    exact h1
  have hd3 : 0 ≤ 4 * (1 / 2 : ℝ) ^ k := by positivity
  have hd6 : 0 ≤ 10 * (1 / 2 : ℝ) ^ k := by positivity
  have hlogN3nonneg : 0 ≤ Real.log ((2 ^ k / 3 : ℕ) : ℝ) := by
    have h1n : 1 ≤ 2 ^ k / 3 := by omega
    have h1 : (1 : ℝ) ≤ ((2 ^ k / 3 : ℕ) : ℝ) := by exact_mod_cast h1n
    exact Real.log_nonneg h1
  have hlogN4nonneg : 0 ≤ Real.log ((2 ^ k / 6 : ℕ) : ℝ) := by
    have h1n : 1 ≤ 2 ^ k / 6 := by omega
    have h1 : (1 : ℝ) ≤ ((2 ^ k / 6 : ℕ) : ℝ) := by exact_mod_cast h1n
    exact Real.log_nonneg h1
  -- perturbation lower bounds for the floored terms
  have hp3 := cop6T_lower_of_log_mem (2 ^ k / 3) (L - Real.log 3) L
    (4 * (1 / 2 : ℝ) ^ k) ht3le ht3ge hlogN3nonneg hu3L hd3 hu3pos hLf
  have hp4 := cop6T_lower_of_log_mem (2 ^ k / 6) (L - Real.log 6) L
    (10 * (1 / 2 : ℝ) ^ k) ht6le ht6ge hlogN4nonneg hu6L hd6 hu6pos hLf
  -- exact shifted evaluations of the unperturbed terms
  have he1 : (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 / 18 + cop6lin * Real.log ((2 ^ k : ℕ) : ℝ)
        + cop6con =
      L ^ 2 / 18 + cop6lin * L + cop6con := by rw [hlogR]
  have he2 : (Real.log ((2 ^ k / 2 : ℕ) : ℝ)) ^ 2 / 18 +
        cop6lin * Real.log ((2 ^ k / 2 : ℕ) : ℝ) + cop6con =
      (L - Real.log 2) ^ 2 / 18 + cop6lin * (L - Real.log 2) + cop6con := by
    rw [hlog2v]
  -- the exact-shift combination is the closed form
  have hcombo : L ^ 2 / 18 + cop6lin * L + cop6con
        + ((L - Real.log 2) ^ 2 / 18 + cop6lin * (L - Real.log 2) + cop6con)
        + 2 * ((L - Real.log 3) ^ 2 / 18 + cop6lin * (L - Real.log 3) + cop6con)
        + 2 * ((L - Real.log 6) ^ 2 / 18 + cop6lin * (L - Real.log 6) + cop6con) =
      L ^ 2 / 3 + famC1 * L + famC0 := by
    unfold famC1 famC0
    rw [hlog6eq]
    ring
  -- the correction weights combine to famCorr
  have hcorr : 2 * (4 * (1 / 2 : ℝ) ^ k) * (L / 9 + cop6lin)
        + 2 * (10 * (1 / 2 : ℝ) ^ k) * (L / 9 + cop6lin) = famCorr k := by
    unfold famCorr
    ring
  -- chain everything
  rw [hlogR]
  rw [he1] at hc1
  rw [he2] at hc2
  rw [← hcorr]
  rw [← hcombo]
  linarith [hfam, hc1, hc2, hc3, hc4, hp3, hp4]

end

end PsiQ2
