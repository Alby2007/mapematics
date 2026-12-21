import PsiQ2.SophieGermain.LowerBound.BrunEndpoint
import PsiQ2.SophieGermain.LowerBound.BrunExpTwo

/-!
# The unconditional Brun endpoint at exponent exactly 2

The exponent-2 Euler product bound (`sgEulerProduct_ge_const_mul_inv_log_sq`,
Brief 47 WS3) substituted into the unchanged Brief-45 assembly. Per the brief,
the sieve level `z(x) = ⌊exp(log x/(320·log log x))⌋`, the truncation structure,
and every constraint verification are reused verbatim — the improved input is
strictly stronger, so the constraints gain slack rather than losing it. Only the
final rate conversion is new. Brief 45's endpoint and corollary are untouched;
`sg_brun_lower_bound_exp_two` is an additional theorem.
-/

noncomputable section

open Finset Real Nat ArithmeticFunction Filter
open scoped Topology

namespace PsiQ2

/-- The sieve level is at least 4 eventually — needed for the exponent-2
product bound's `4 ≤ z` side condition. Same proof as `three_le_sieveLevel`
with the slack `exp W/2 ≥ 7/2 > 3`. -/
theorem four_le_sieveLevel (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    4 ≤ sgBrunSieveLevel x := by
  have h1 := half_exp_le_sieveLevel x hx
  have hW := sgBrunExponent_ge_two x hx
  have hexp : Real.exp 2 ≤ Real.exp (sgBrunExponent x) := Real.exp_le_exp.mpr hW
  have h7 := seven_le_exp_two
  have h35 : (7 : ℝ) / 2 ≤ (sgBrunSieveLevel x : ℝ) := by linarith
  by_contra hc
  push_neg at hc
  have hz3 : sgBrunSieveLevel x ≤ 3 := by omega
  have hbad : (sgBrunSieveLevel x : ℝ) ≤ 3 := by exact_mod_cast hz3
  linarith

/-- **The exponent-2 rate conversion**: the quartered Euler product dominates
the explicit rate `c·(log log x)²/(log x)²` with
`c = 320²·exp(−sgExpTwoConst)/4`. The exponent is exactly `2` — the classical
Brun dimension-2 rate — because the improved Mertens input enters with leading
constant exactly `1`. -/
theorem eulerProduct_quarter_ge_rate_two (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x)) :
    (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
        (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 ≤
      sgEulerProduct (sgBrunSieveLevel x) / 4 := by
  have hz4 := four_le_sieveLevel x hx
  have hV := sgEulerProduct_ge_const_mul_inv_log_sq hz4
  have hlogz := log_sieveLevel_le x hx
  have hWpos : (0 : ℝ) < sgBrunExponent x := by
    have := sgBrunExponent_ge_two x hx
    linarith
  have hlogzpos : (0 : ℝ) < Real.log (sgBrunSieveLevel x) := by
    have h1 : Real.log 4 ≤ Real.log (sgBrunSieveLevel x) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hz4
    have h4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  -- inverse-squared comparison: `(W⁻¹)² ≤ (log z)⁻¹²` since `log z ≤ W`
  have hinv : (sgBrunExponent x)⁻¹ ≤ (Real.log (sgBrunSieveLevel x))⁻¹ :=
    (inv_le_inv₀ hWpos hlogzpos).mpr hlogz
  have hsq : ((sgBrunExponent x)⁻¹) ^ 2 ≤ ((Real.log (sgBrunSieveLevel x))⁻¹) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hinv hinv (inv_nonneg.mpr hWpos.le) (inv_nonneg.mpr hlogzpos.le)
  -- rewrite `W⁻¹` into the explicit rate
  have hWinv : (sgBrunExponent x)⁻¹ = 320 * Real.log (Real.log x) / Real.log x := by
    have hWdef : sgBrunExponent x = Real.log x / (320 * Real.log (Real.log x)) := rfl
    rw [hWdef, inv_div]
  have step3 : ((sgBrunExponent x)⁻¹) ^ 2 =
      (320 * Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
    rw [hWinv, div_pow]
  have step4 : (320 * Real.log (Real.log x)) ^ 2 =
      320 ^ 2 * (Real.log (Real.log x)) ^ 2 := by rw [mul_pow]
  have hexppos : (0 : ℝ) ≤ Real.exp (-sgExpTwoConst) := (Real.exp_pos _).le
  have hscale : Real.exp (-sgExpTwoConst) * ((sgBrunExponent x)⁻¹) ^ 2 ≤
      Real.exp (-sgExpTwoConst) * ((Real.log (sgBrunSieveLevel x))⁻¹) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hexppos
  have hVq := div_le_div_of_nonneg_right hV (by norm_num : (0 : ℝ) ≤ 4)
  have key : Real.exp (-sgExpTwoConst) * ((Real.log (sgBrunSieveLevel x))⁻¹) ^ 2 / 4 ≤
      sgEulerProduct (sgBrunSieveLevel x) / 4 := by
    have hmul : Real.exp (-sgExpTwoConst) * ((Real.log (sgBrunSieveLevel x))⁻¹) ^ 2 =
        Real.exp (-sgExpTwoConst) * (Real.log (sgBrunSieveLevel x))⁻¹ ^ 2 := by ring
    rw [hmul]
    exact div_le_div_of_nonneg_right hV (by norm_num : (0 : ℝ) ≤ 4)
  have hfin : Real.exp (-sgExpTwoConst) * ((sgBrunExponent x)⁻¹) ^ 2 / 4 ≤
      sgEulerProduct (sgBrunSieveLevel x) / 4 :=
    (div_le_div_of_nonneg_right hscale (by norm_num : (0 : ℝ) ≤ 4)).trans key
  have hrew : Real.exp (-sgExpTwoConst) * ((sgBrunExponent x)⁻¹) ^ 2 / 4 =
      (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
        (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
    rw [step3, step4]
    ring
  rw [hrew] at hfin
  exact hfin

/-- The exponent-2 constant is positive. -/
theorem brun_const_two_pos :
    (0 : ℝ) < 320 ^ 2 * Real.exp (-sgExpTwoConst) / 4 := by positivity

/-- **The endpoint theorem at exponent exactly 2** — the classical Brun rate,
unconditional. There exist `c > 0` and `x₀` such that for all `x ≥ x₀`,

  `sgSurvivorCount x (z x) ≥ c·x·(log log x)²/(log x)²`

at the explicit sieve level `z(x) = ⌊exp(log x/(320·log log x))⌋`. The exponent
`2` is the dimension-2 Brun rate; it is exactly the `1` in the improved
prime-reciprocal input `Σ_{p≤z} 1/p ≤ log log z + C` propagated through the
dimension-2 Euler product. No black-boxed inputs anywhere in the chain. -/
theorem sg_brun_lower_bound_exp_two :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) ≥
        c * (x : ℝ) * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
  have htend : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ x : ℕ in atTop, 2560 ≤ Real.log (Real.log x) :=
    htend.eventually_ge_atTop 2560
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨320 ^ 2 * Real.exp (-sgExpTwoConst) / 4, brun_const_two_pos, x₀, fun x hxl => ?_⟩
  have hx : 2560 ≤ Real.log (Real.log x) := hx₀ x hxl
  have hcount := count_ge_quarter_eulerProduct_at_large x hx
  have hrate := eulerProduct_quarter_ge_rate_two x hx
  have hxnn : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hmul : (x : ℝ) * ((320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
      (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) ≤
      (x : ℝ) * (sgEulerProduct (sgBrunSieveLevel x) / 4) :=
    mul_le_mul_of_nonneg_left hrate hxnn
  have hrw : (x : ℝ) * ((320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
      (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) =
      (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) * (x : ℝ) *
        (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by ring
  rw [hrw] at hmul
  have hcount' : (x : ℝ) * (sgEulerProduct (sgBrunSieveLevel x) / 4) ≤
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) := by
    have h := hcount
    rw [mul_div_assoc] at h
    exact h
  exact hmul.trans hcount'

end PsiQ2
