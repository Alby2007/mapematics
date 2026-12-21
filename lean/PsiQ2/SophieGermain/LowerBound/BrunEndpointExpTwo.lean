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
  push Not at hc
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

/-- Power comparison at exponent 4: `(u/8)^4 ≤ exp(u/2)` — same elementary
proof as `exp_half_ge_pow18`. -/
theorem exp_half_ge_pow4 (u : ℝ) (hu : 0 ≤ u) : (u / 8) ^ 4 ≤ Real.exp (u / 2) := by
  have key : u / 8 + 1 ≤ Real.exp (u / 8) := add_one_le_exp (u / 8)
  have hnn8 : (0:ℝ) ≤ u / 8 + 1 := by linarith
  have hpow : (u / 8 + 1) ^ 4 ≤ (Real.exp (u / 8)) ^ 4 :=
    pow_le_pow_left₀ hnn8 key 4
  have hexpand : (Real.exp (u / 8)) ^ 4 = Real.exp (u / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexpand] at hpow
  have hsmall : (u / 8) ^ 4 ≤ (u / 8 + 1) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  exact hsmall.trans hpow

/-- The exponent-2 structural comparison: at positive `lx` with `llx² ≥ 1` and
`lx² ≥ 2·8⁴/c`, the rate dominates twice the square root, cross-multiplied.
Far weaker than the exponent-16 comparison — same proof shape. -/
theorem brun_rate_comparison_two (lx llx c : ℝ) (hlx : 0 < lx) (hc : 0 < c)
    (hll1 : 1 ≤ llx ^ 2) (hbig : 2 * 8 ^ 4 / c ≤ lx ^ 2) :
    2 * Real.exp (lx / 2) * lx ^ 2 ≤ c * Real.exp lx * llx ^ 2 := by
  have he4 := exp_half_ge_pow4 lx hlx.le
  have hexp_split : Real.exp lx = Real.exp (lx / 2) * Real.exp (lx / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_pos : (0:ℝ) < Real.exp (lx / 2) := Real.exp_pos _
  have hcore : 2 * lx ^ 2 ≤ c * llx ^ 2 * (lx / 8) ^ 4 := by
    have hpow4 : (lx / 8) ^ 4 = lx ^ 4 / 8 ^ 4 := by rw [div_pow]
    rw [hpow4]
    have hkey : 2 * 8 ^ 4 ≤ c * llx ^ 2 * lx ^ 2 := by
      have h1 : 2 * 8 ^ 4 ≤ c * lx ^ 2 := by
        rw [div_le_iff₀ hc] at hbig
        linarith
      have h2 : c * lx ^ 2 ≤ c * llx ^ 2 * lx ^ 2 := by
        have hstep : c * lx ^ 2 * 1 ≤ c * lx ^ 2 * llx ^ 2 :=
          mul_le_mul_of_nonneg_left hll1 (by positivity)
        have e1 : c * lx ^ 2 * 1 = c * lx ^ 2 := by ring
        have e2 : c * lx ^ 2 * llx ^ 2 = c * llx ^ 2 * lx ^ 2 := by ring
        rw [e1, e2] at hstep
        exact hstep
      exact h1.trans h2
    have htarget : 2 * lx ^ 2 * 8 ^ 4 ≤ c * llx ^ 2 * lx ^ 4 := by
      have h4 : c * llx ^ 2 * lx ^ 4 = lx ^ 2 * (c * llx ^ 2 * lx ^ 2) := by ring
      have h3 : 2 * lx ^ 2 * 8 ^ 4 = lx ^ 2 * (2 * 8 ^ 4) := by ring
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)
    have hA : (2:ℝ) ≤ c * llx ^ 2 * lx ^ 2 / 8 ^ 4 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 ^ 4)]
      exact hkey
    have hB : 2 * lx ^ 2 ≤ (c * llx ^ 2 * lx ^ 2 / 8 ^ 4) * lx ^ 2 :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have hC : (c * llx ^ 2 * lx ^ 2 / 8 ^ 4) * lx ^ 2 =
        c * llx ^ 2 * (lx ^ 4 / 8 ^ 4) := by ring
    rw [hC] at hB
    exact hB
  calc 2 * Real.exp (lx / 2) * lx ^ 2
      = (2 * lx ^ 2) * Real.exp (lx / 2) := by ring
    _ ≤ (c * llx ^ 2 * (lx / 8) ^ 4) * Real.exp (lx / 2) :=
        mul_le_mul_of_nonneg_right hcore hexp_pos.le
    _ ≤ (c * llx ^ 2 * Real.exp (lx / 2)) * Real.exp (lx / 2) := by
        apply mul_le_mul_of_nonneg_right ?_ hexp_pos.le
        exact mul_le_mul_of_nonneg_left he4 (by positivity)
    _ = c * Real.exp lx * llx ^ 2 := by
        rw [hexp_split]
        ring

/-- The exponent-2 count dominates `√x` whenever `log log x ≥ 2560`,
`log log x ≥ 1`, and `log x` exceeds the explicit constant `√(2·8⁴/c₂)`. -/
theorem count_gt_sqrt_of_large_exp_two (x : ℕ) (hx : 2560 ≤ Real.log (Real.log x))
    (hx1 : 1 ≤ Real.log (Real.log x))
    (hxbig : Real.sqrt (2 * 8 ^ 4 /
        (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4)) ≤ Real.log x) :
    (Real.sqrt x : ℝ) < sgSurvivorCount x (sgBrunSieveLevel x) := by
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx
  have hcount := count_ge_quarter_eulerProduct_at_large x hx
  have hrate := eulerProduct_quarter_ge_rate_two x hx
  have hxnn : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hmul : (x : ℝ) * ((320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
      (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) ≤
      (x : ℝ) * (sgEulerProduct (sgBrunSieveLevel x) / 4) :=
    mul_le_mul_of_nonneg_left hrate hxnn
  have hcount' : (x : ℝ) * (sgEulerProduct (sgBrunSieveLevel x) / 4) ≤
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) := by
    have h := hcount
    rw [mul_div_assoc] at h
    exact h
  have hmain : (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) * (x : ℝ) *
      (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 ≤
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) := by
    have hrw : (x : ℝ) * ((320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
        (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) =
        (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) * (x : ℝ) *
          (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by ring
    rw [hrw] at hmul
    exact hmul.trans hcount'
  have hxpos : (0:ℝ) < x := by
    have hx2 : 2 ≤ x := by
      by_contra hcon
      push Not at hcon
      have hxle : x ≤ 1 := by omega
      interval_cases x <;> norm_num at hx
    have h1x : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    linarith
  have hsqrt_eq : Real.sqrt x = Real.exp (Real.log x / 2) := by
    have e : Real.exp (Real.log x / 2) = Real.exp (Real.log (Real.sqrt x)) := by
      congr 1
      rw [Real.log_sqrt hxnn]
    rw [e, Real.exp_log (Real.sqrt_pos.mpr hxpos)]
  have hxeq : (x : ℝ) = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
  have hsqbig : 2 * 8 ^ 4 / (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) ≤
      (Real.log x) ^ 2 := by
    have h1 : (Real.sqrt (2 * 8 ^ 4 /
        (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4))) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hxbig 2
    rw [Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hll1 : (1:ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by
    have h1p : (1:ℝ) ^ 2 ≤ (Real.log (Real.log x)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hx1 2
    simpa using h1p
  have hkey := brun_rate_comparison_two (Real.log x) (Real.log (Real.log x))
    (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) hpos brun_const_two_pos hll1 hsqbig
  rw [← hxeq, ← hsqrt_eq] at hkey
  have hcmp : 2 * Real.sqrt x ≤ (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) *
      (x : ℝ) * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (Real.log x) ^ 2)]
    exact hkey
  have hsqrtpos : (0:ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  calc (Real.sqrt x : ℝ) < 2 * Real.sqrt x := by linarith
    _ ≤ (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4) * (x : ℝ) *
        (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := hcmp
    _ ≤ sgSurvivorCount x (sgBrunSieveLevel x) := hmain

/-- **The survivor-Ω core**, parameterized by the counting comparison: whenever
the survivor count dominates `√x` at `log log x ≥ 2560`, there is a survivor in
the upper dyadic range with `Ω(n(2n+1)) ≤ 3840·log log n`. Every input-dependent
fact enters only through the counting hypothesis; the constant `3840` is pure
sieve-level geometry (the `320` and the `log(3x²)` slack), independent of the
Mertens exponent — which is why the refinement does not improve it. -/
theorem omega_large_survivor_core (x : ℕ) (hx2560 : 2560 ≤ Real.log (Real.log x))
    (hcnt : (Real.sqrt x : ℝ) < sgSurvivorCount x (sgBrunSieveLevel x)) :
    ∃ n : ℕ, Real.sqrt x < (n : ℝ) ∧ sgSurvivor x (sgBrunSieveLevel x) n ∧
      ((n * (2 * n + 1)).primeFactorsList.length : ℝ) ≤
        3840 * Real.log (Real.log n) := by
  have ⟨hpos, hnn⟩ := brun_log_pos_of_large x hx2560
  -- existence of a large survivor by counting
  have hex : ∃ n : ℕ, Real.sqrt x < (n : ℝ) ∧ sgSurvivor x (sgBrunSieveLevel x) n := by
    by_contra hcon
    push Not at hcon
    classical
    have hsub : (Finset.Icc 1 x).filter (fun n => sgSurvivor x (sgBrunSieveLevel x) n) ⊆
        Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnIcc, hnsv⟩ := hn
      have hsmall : (n : ℝ) ≤ Real.sqrt x := by
        by_contra hlg
        push Not at hlg
        exact hcon n hlg hnsv
      have hfloor : n ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor hsmall
      exact Finset.mem_Icc.mpr ⟨Finset.mem_Icc.mp hnIcc |>.1, hfloor⟩
    have hcardle : sgSurvivorCount x (sgBrunSieveLevel x) ≤ ⌊Real.sqrt x⌋₊ := by
      have h1 : sgSurvivorCount x (sgBrunSieveLevel x) =
          ((Finset.Icc 1 x).filter (fun n => sgSurvivor x (sgBrunSieveLevel x) n)).card := rfl
      rw [h1]
      calc ((Finset.Icc 1 x).filter (fun n => sgSurvivor x (sgBrunSieveLevel x) n)).card
          ≤ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).card := Finset.card_le_card hsub
        _ = ⌊Real.sqrt x⌋₊ := by rw [Nat.card_Icc]; omega
    have hfloorle : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hcast : (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by
      exact_mod_cast hcardle
    linarith
  obtain ⟨n, hnlarge, hnsv⟩ := hex
  refine ⟨n, hnlarge, hnsv, ?_⟩
  -- the Ω chain, identical to the exponent-16 case: sieve-level geometry only
  have hn0 : n ≠ 0 := by
    have hsp : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg _
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this.ne'
  have hz3 := three_le_sieveLevel x hx2560
  have h1 := omega_log_mul_le hnsv hn0
  have h2 := half_exp_le_log_sieveLevel x hx2560
  have hW2 := sgBrunExponent_ge_two x hx2560
  have hWpos : (0:ℝ) < sgBrunExponent x := by linarith
  have hlogz1 : Real.log (sgBrunSieveLevel x) ≤ Real.log ((sgBrunSieveLevel x : ℝ) + 1) := by
    apply Real.log_le_log
    · have : (0:ℝ) < (sgBrunSieveLevel x : ℝ) := by
        have hz3r : (3:ℝ) ≤ sgBrunSieveLevel x := by exact_mod_cast hz3
        linarith
      exact this
    · linarith
  have h3 : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) *
      (sgBrunExponent x / 2) ≤ Real.log (3 * (x : ℝ) ^ 2) := by
    have hnn0 : (0:ℝ) ≤ ((n * (2 * n + 1)).primeFactorsList.length : ℝ) := by positivity
    have hmul : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) * (sgBrunExponent x / 2) ≤
        ((n * (2 * n + 1)).primeFactorsList.length : ℝ) * Real.log ((sgBrunSieveLevel x : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left ?_ hnn0
      linarith
    exact hmul.trans h1
  have h4 : Real.log (3 * (x : ℝ) ^ 2) ≤ 3 * Real.log x := by
    have hxp : (0:ℝ) < x := by
      have hx2 : 2 ≤ x := by
        by_contra hcon2
        push Not at hcon2
        have hxle : x ≤ 1 := by omega
        interval_cases x <;> norm_num at hx2560
      have h1x : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
      linarith
    have hsplit : Real.log (3 * (x : ℝ) ^ 2) = Real.log 3 + 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    have h32 : Real.log 3 ≤ Real.log x := by
      have hsq := brun_log_ge_quarter_sq x hx2560
      have h3l := log_three_lt_two
      nlinarith
    linarith
  have h5 : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) * sgBrunExponent x ≤
      6 * Real.log x := by
    have e : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) * sgBrunExponent x =
        2 * (((n * (2 * n + 1)).primeFactorsList.length : ℝ) * (sgBrunExponent x / 2)) := by ring
    rw [e]
    linarith [h3, h4]
  have hcan := brun_exponent_mul_loglog x hx2560
  have h6 : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) * (Real.log x / 320) ≤
      6 * Real.log x * Real.log (Real.log x) := by
    have hmul := mul_le_mul_of_nonneg_left h5 (le_of_lt hnn)
    have e1 : Real.log (Real.log x) *
        (((n * (2 * n + 1)).primeFactorsList.length : ℝ) * sgBrunExponent x) =
        ((n * (2 * n + 1)).primeFactorsList.length : ℝ) *
          (Real.log (Real.log x) * sgBrunExponent x) := by ring
    have e2 : Real.log (Real.log x) * (6 * Real.log x) = 6 * Real.log x * Real.log (Real.log x) := by ring
    rw [e1, e2, hcan] at hmul
    exact hmul
  have h7 : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) ≤
      1920 * Real.log (Real.log x) := by
    have e1 : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) * (Real.log x / 320) =
        (((n * (2 * n + 1)).primeFactorsList.length : ℝ) / 320) * Real.log x := by ring
    have e2 : 6 * Real.log x * Real.log (Real.log x) =
        (6 * Real.log (Real.log x)) * Real.log x := by ring
    rw [e1, e2] at h6
    have h7' : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) / 320 ≤
        6 * Real.log (Real.log x) :=
      le_of_mul_le_mul_right h6 hpos
    have h8 := mul_le_mul_of_nonneg_right h7' (by norm_num : (0:ℝ) ≤ 320)
    have e3 : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) / 320 * 320 =
        ((n * (2 * n + 1)).primeFactorsList.length : ℝ) := by field_simp
    have e4 : 6 * Real.log (Real.log x) * 320 = 1920 * Real.log (Real.log x) := by ring
    rw [e3, e4] at h8
    exact h8
  have hnpos : (0:ℝ) < n := by
    have hsp : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg _
    linarith
  have hln : Real.log x / 2 < Real.log n := by
    have hsqrtlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (Nat.cast_nonneg x)
    have hlt : Real.log (Real.sqrt x) < Real.log n :=
      Real.log_lt_log (Real.sqrt_pos.mpr (by
        have hx2 : 2 ≤ x := by
          by_contra hcon2
          push Not at hcon2
          have hxle : x ≤ 1 := by omega
          interval_cases x <;> norm_num at hx2560
        have h1x : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
        linarith)) hnlarge
    rw [hsqrtlog] at hlt
    exact hlt
  have hlln : Real.log (Real.log x) - Real.log 2 < Real.log (Real.log n) := by
    have hposhalf : (0:ℝ) < Real.log x / 2 := by linarith
    have hlt2 : Real.log (Real.log x / 2) < Real.log (Real.log n) :=
      Real.log_lt_log hposhalf hln
    have heq : Real.log (Real.log x / 2) = Real.log (Real.log x) - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
    rw [heq] at hlt2
    exact hlt2
  have hlln1 : (1:ℝ) ≤ Real.log (Real.log n) := by
    have h2l := log_two_lt_one
    linarith
  have hll_double : Real.log (Real.log x) ≤ 2 * Real.log (Real.log n) := by
    have h2l := log_two_lt_one
    linarith
  have hfinal : ((n * (2 * n + 1)).primeFactorsList.length : ℝ) ≤
      3840 * Real.log (Real.log n) := by
    have hmul := mul_le_mul_of_nonneg_left hll_double (by positivity :
      (0:ℝ) ≤ ((n * (2 * n + 1)).primeFactorsList.length : ℝ))
    have e : (0:ℝ) ≤ (0:ℝ) := le_rfl
    linarith [h7]
  exact hfinal

/-- **The exponent-2 omega corollary**: the same statement as Brief 45's —
re-derived here from the exponent-2 endpoint alone, demonstrating that the
corollary chain closes under the improved input with no reference to the
exponent-16 rate. The constant `3840` is unchanged because it is sieve-level
geometry, not Mertens-exponent dependent. -/
theorem sg_brun_omega_corollary_exp_two :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∃ n : ℕ,
      Real.sqrt x < (n : ℝ) ∧ sgSurvivor x (sgBrunSieveLevel x) n ∧
        ((n * (2 * n + 1)).primeFactorsList.length : ℝ) ≤
          3840 * Real.log (Real.log n) := by
  have htend : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend2 : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ev1 : ∀ᶠ x : ℕ in atTop, 2560 ≤ Real.log (Real.log x) :=
    htend.eventually_ge_atTop 2560
  have ev3 : ∀ᶠ x : ℕ in atTop,
      Real.sqrt (2 * 8 ^ 4 / (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4)) ≤
        Real.log x :=
    htend2.eventually_ge_atTop _
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ev1.and ev3)
  refine ⟨x₀, fun x hxl => ?_⟩
  have hx2560 : 2560 ≤ Real.log (Real.log x) := (hx₀ x hxl).1
  have hxbig : Real.sqrt (2 * 8 ^ 4 /
      (320 ^ 2 * Real.exp (-sgExpTwoConst) / 4)) ≤ Real.log x := (hx₀ x hxl).2
  have hx1 : 1 ≤ Real.log (Real.log x) := by linarith
  have hcnt := count_gt_sqrt_of_large_exp_two x hx2560 hx1 hxbig
  exact omega_large_survivor_core x hx2560 hcnt

/-- **The exponent-2 infinitude packaging**: unboundedly many `n` with
`Ω(n(2n+1)) ≤ 3840·log log n`, from the exponent-2 endpoint alone. -/
theorem sg_brun_omega_unbounded_exp_two :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ((n * (2 * n + 1)).primeFactorsList.length : ℝ) ≤
        3840 * Real.log (Real.log n) := by
  obtain ⟨x₀, hx₀⟩ := sg_brun_omega_corollary_exp_two
  intro B
  obtain ⟨n, hnlarge, hnsv, homega⟩ := hx₀ (x₀ + B ^ 2 + 1) (by omega)
  refine ⟨n, ?_, homega⟩
  have hB : (B : ℝ) < Real.sqrt (x₀ + B ^ 2 + 1 : ℕ) := by
    have hsq : (B : ℝ) ^ 2 < ((x₀ + B ^ 2 + 1 : ℕ) : ℝ) := by
      have h1 : ((x₀ + B ^ 2 + 1 : ℕ) : ℝ) = x₀ + B ^ 2 + 1 := by push_cast; ring
      rw [h1]
      have hBnn : (0:ℝ) ≤ x₀ := Nat.cast_nonneg _
      nlinarith
    have hlt := (lt_sqrt (x := (B : ℝ)) (y := ((x₀ + B ^ 2 + 1 : ℕ) : ℝ))
      (Nat.cast_nonneg B)).mpr ?_
    · exact hlt
    · push_cast at hsq ⊢
      convert hsq using 2
  have : (B : ℝ) < n := hB.trans hnlarge
  have hnat : B < n := by exact_mod_cast this
  omega

end PsiQ2
