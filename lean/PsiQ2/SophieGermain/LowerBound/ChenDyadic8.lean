import PsiQ2.SophieGermain.LowerBound.SwitchedSieveGen
import PsiQ2.SophieGermain.LowerBound.ChenCount

/-!
# The dyadic Chen chain at `(α, β) = (1/8, 3/10)` (Brief 100, WS1)

`ChenDyadic.lean` and `ChenCount.lean` (Briefs 75 and 93, frozen) assemble Chen's weighted
sum at the frozen exponents `(1/10, 997/3000)`. Briefs 97–99 proved every piece of the
same argument at `(1/8, 3/10)`:
* the sieve side `chenMainSmall8_combined` (Brief 98), for `2·S₁ − S₂`;
* the switched side `switchedSum8_upper` (Brief 99), for `½T₀ + T₁`;
* the margin with the grid densities `chenMarginD8_ge` (Brief 99), `⩾ 1/100`.

This file assembles them:
* `dyadicSupport8`, `dyadicWeighted8`: the support (the primes `p ∈ (x, 2x]` with no odd
  prime factor of `2p + 1` below `x^{1/8}`) and the sum of Chen's weight at
  `z = ⌈x^{1/8}⌉`, `y = ⌈x^{3/10}⌉`, `N = 4x + 3`;
* `dyadicWeighted8_ge`: `2S₁ − S₂ − T₀ − 2T₁ ⩽ Σ w`, unconditional;
* `NS_lt_zGen_mul_yGen_cube8`: `4x + 3 < z·y³` eventually, from `α + 3β = 41/40`;
* `V1_zChenGen_ge`: `vConst/log x ⩽ V₁(x^α)` for `0 < α ⩽ 1`, `x ⩾ 2`;
* `dyadicWeighted8_ge_quant`, conditional on `linearSieve_obligation` and
  `siegelWalfisz_obligation`, and its `_proved` form with no premises.

No frozen file is edited. Nothing here concerns `2p + 1` prime.
-/

namespace PsiQ2.ChenDyadic8

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms
  PsiQ2.ChenParamsGen PsiQ2.ChenMainTermsGen PsiQ2.ChenSmallTermGen
  PsiQ2.SwitchedDistributionGen PsiQ2.SwitchedSieveGen PsiQ2.SwitchedGrid8

/-! ### The support and the weighted sum -/

/-- The dyadic support at `x^{1/8}`: the primes `p ∈ (x, 2x]` with no odd prime factor of
`2p + 1` below `x^{1/8}` (`S1Gen (1/8)`'s set). -/
noncomputable def dyadicSupport8 (x : ℕ) : Finset ℕ :=
  (primesIn x).filter fun p => ∀ q ∈ P1Gen (1 / 8) x, ¬ q ∣ 2 * p + 1

theorem card_dyadicSupport8 (x : ℕ) : (dyadicSupport8 x).card = S1Gen (1 / 8) x := rfl

/-- **The dyadic weighted sum at `(1/8, 3/10)`**: `Σ_p w(2p + 1)` with Chen's integerised
weight at `z = ⌈x^{1/8}⌉`, `y = ⌈x^{3/10}⌉`, `N = 4x + 3`. -/
noncomputable def dyadicWeighted8 (x : ℕ) : ℝ :=
  ∑ p ∈ dyadicSupport8 x,
    (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ)

theorem mem_dyadicSupport8 {x p : ℕ} :
    p ∈ dyadicSupport8 x ↔
      (x + 1 ≤ p ∧ p < 2 * x + 1 ∧ p.Prime) ∧ ∀ q ∈ P1Gen (1 / 8) x, ¬ q ∣ 2 * p + 1 := by
  simp only [dyadicSupport8, primesIn, mem_filter, mem_Ico, and_assoc]

theorem switchedAGen8_zero_eq (x m : ℕ) :
    switchedAGen (1 / 8) (3 / 10) 0 x m =
      (chenTriplesSmall (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) m).card := by
  simp [switchedAGen, switchedTriplesGen]

theorem switchedAGen8_one_eq (x m : ℕ) :
    switchedAGen (1 / 8) (3 / 10) 1 x m =
      (chenTriplesLarge (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) m).card := by
  simp [switchedAGen, switchedTriplesGen]

/-- The small-prime counts over the support sum to `S2Gen (1/8) (3/10)`. -/
theorem sum_smallCount_eq_S2Gen8 (x : ℕ) :
    ∑ p ∈ dyadicSupport8 x, chenSmallCount (zGen (1 / 8) x) (yGen (3 / 10) x) (2 * p + 1) =
      S2Gen (1 / 8) (3 / 10) x := by
  set R := primesRange (zChenGen (1 / 8) x) ((x : ℝ) ^ ((3 : ℝ) / 10)) with hR
  have hstep : ∀ p ∈ dyadicSupport8 x,
      chenSmallCount (zGen (1 / 8) x) (yGen (3 / 10) x) (2 * p + 1) =
        (R.filter fun q => q ∣ 2 * p + 1).card := by
    intro p _
    unfold chenSmallCount
    congr 1
    ext q
    simp only [mem_filter, Nat.mem_primeFactors, hR, mem_primesRange, le_zGen_iff, lt_yGen_iff,
      zChenGen]
    constructor
    · rintro ⟨⟨hq, hqd, -⟩, h1, h2⟩
      exact ⟨⟨hq, h1, by norm_num at h2 ⊢; exact h2⟩, hqd⟩
    · rintro ⟨⟨hq, h1, h2⟩, hqd⟩
      exact ⟨⟨hq, hqd, by omega⟩, h1, by norm_num at h2 ⊢; exact h2⟩
  rw [sum_congr rfl hstep]
  unfold S2Gen
  rw [← hR]
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  unfold dyadicSupport8
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : ∀ r ∈ P1Gen (1 / 8) x, ¬ r ∣ 2 * p + 1 <;> by_cases h2 : q ∣ 2 * p + 1 <;>
    simp [h1, h2]

/-- **The decomposition, as an inequality, at `(1/8, 3/10)`**:
`2S₁ − S₂ − T₀ − 2T₁ ⩽ Σ w`, with `S1Gen`, `S2Gen` and the switched sums `switchedTGen` over
all of `(x, 2x]`. Unconditional; the proof of `dyadicWeighted_ge` at the new exponents. -/
theorem dyadicWeighted8_ge (x : ℕ) :
    2 * (S1Gen (1 / 8) x : ℝ) - (S2Gen (1 / 8) (3 / 10) x : ℝ) -
        switchedTGen (1 / 8) (3 / 10) 0 x - 2 * switchedTGen (1 / 8) (3 / 10) 1 x ≤
      dyadicWeighted8 x := by
  unfold dyadicWeighted8
  simp only [chenWeight2_cast, sum_sub_distrib, sum_const, card_dyadicSupport8, nsmul_eq_mul,
    ← mul_sum]
  have hS2 : ∑ p ∈ dyadicSupport8 x,
      (chenSmallCount (zGen (1 / 8) x) (yGen (3 / 10) x) (2 * p + 1) : ℝ) =
        S2Gen (1 / 8) (3 / 10) x := by
    rw [← Nat.cast_sum, sum_smallCount_eq_S2Gen8]
  have hsub : dyadicSupport8 x ⊆ primesIn x := filter_subset _ _
  have hT0 : ∑ p ∈ dyadicSupport8 x,
      ((chenTriplesSmall (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1)).card : ℝ) ≤
        switchedTGen (1 / 8) (3 / 10) 0 x := by
    unfold switchedTGen
    simp_rw [switchedAGen8_zero_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hT1 : ∑ p ∈ dyadicSupport8 x,
      ((chenTriplesLarge (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1)).card : ℝ) ≤
        switchedTGen (1 / 8) (3 / 10) 1 x := by
    unfold switchedTGen
    simp_rw [switchedAGen8_one_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  rw [hS2]
  linarith

/-! ### The numerology -/

/-- `4x + 3 < z·y³` eventually, at `z = ⌈x^{1/8}⌉`, `y = ⌈x^{3/10}⌉`: the exponents give
`(1/8 + 3/10) + 2·(3/10) = 41/40 ⩾ 201/200`. -/
theorem NS_lt_zGen_mul_yGen_cube8 :
    ∀ᶠ x : ℕ in atTop, NS x < zGen (1 / 8) x * yGen (3 / 10) x ^ 3 := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hz : (x : ℝ) ^ ((1 : ℝ) / 8) ≤ zGen (1 / 8) x := Nat.le_ceil _
  have hy : (x : ℝ) ^ ((3 : ℝ) / 10) ≤ yGen (3 / 10) x := Nat.le_ceil _
  have h1 : (x : ℝ) ^ ((1 : ℝ) / 8 + 3 / 10) ≤ ((zGen (1 / 8) x * yGen (3 / 10) x : ℕ) : ℝ) := by
    rw [Real.rpow_add' hx0 (by norm_num), Nat.cast_mul]
    exact mul_le_mul hz hy (by positivity) (Nat.cast_nonneg _)
  have h := four_mul_add_three_lt_of hx1 h4 h1 hy (by norm_num)
  have : ((NS x : ℕ) : ℝ) < ((zGen (1 / 8) x * yGen (3 / 10) x ^ 3 : ℕ) : ℝ) := by
    unfold NS
    push_cast at h ⊢
    calc 4 * (x : ℝ) + 3 < (zGen (1 / 8) x : ℝ) * yGen (3 / 10) x * yGen (3 / 10) x ^ 2 := h
      _ = (zGen (1 / 8) x : ℝ) * yGen (3 / 10) x ^ 3 := by ring
  exact_mod_cast this

/-! ### The lower bound for `V₁` -/

/-- **`V₁(x^α) ⩾ c₀/log x`** for `0 < α ⩽ 1` and `x ⩾ 2`, `c₀ = vConst`. The proof of
`V1_zChen_ge` (Brief 75) with `1/10` replaced by `α`: it uses only `1 < x^α ⩽ x`, so that
`N = ⌈x^α⌉` satisfies `2 ⩽ N ⩽ x`, and Brief 72's `V_ge` at `N`. Unconditional. -/
theorem V1_zChenGen_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℕ} (hx : 2 ≤ x) :
    vConst / Real.log x ≤ V1 (zChenGen α x) := by
  set N := ⌈zChenGen α x⌉₊ with hN
  have hxr : (1 : ℝ) < x := by exact_mod_cast hx
  have hN2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < zChenGen α x := Real.one_lt_rpow hxr hα0
    have : 1 < N := Nat.lt_ceil.mpr (by exact_mod_cast h1)
    omega
  have hNx : N ≤ x := Nat.ceil_le.mpr (by
    unfold zChenGen
    calc (x : ℝ) ^ α ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxr.le hα1
      _ = x := Real.rpow_one _)
  have hsub : oddPrimesBelow (zChenGen α x) ⊆ oddPrimesLE N := by
    intro q hq
    rw [mem_oddPrimesBelow] at hq
    rw [mem_oddPrimesLE]
    exact ⟨(Nat.lt_ceil.mpr hq.2.2).le, hq.1, hq.2.1⟩
  have hfac : ∀ q ∈ oddPrimesLE N, 0 ≤ 1 - gInst q ∧ 1 - gInst q ≤ 1 := by
    intro q hq
    rw [mem_oddPrimesLE] at hq
    have h3 : 3 ≤ q := by have := hq.2.1.two_le; omega
    have := factor_pos h3
    have h3r : (3 : ℝ) ≤ q := by exact_mod_cast h3
    unfold gInst
    constructor
    · exact this.le
    · have : 0 ≤ 1 / ((q : ℝ) - 1) := by
        apply div_nonneg zero_le_one; linarith
      linarith
  have hle : ∏ q ∈ oddPrimesLE N, (1 - gInst q) ≤ V1 (zChenGen α x) := by
    rw [← prod_sdiff hsub]
    unfold V1
    have h1 : ∏ q ∈ oddPrimesLE N \ oddPrimesBelow (zChenGen α x), (1 - gInst q) ≤ 1 :=
      prod_le_one₀ (fun q hq => (hfac q (mem_sdiff.mp hq).1).1)
        (fun q hq => (hfac q (mem_sdiff.mp hq).1).2)
    have h2 : 0 ≤ ∏ q ∈ oddPrimesBelow (zChenGen α x), (1 - gInst q) :=
      prod_nonneg fun q hq => (hfac q (hsub hq)).1
    have h3 : ∏ q ∈ oddPrimesBelow (zChenGen α x), (1 - gInst q) =
        ∏ q ∈ oddPrimesBelow (zChenGen α x), (1 - 1 / ((q : ℝ) - 1)) := rfl
    calc (∏ q ∈ oddPrimesLE N \ oddPrimesBelow (zChenGen α x), (1 - gInst q)) *
          ∏ q ∈ oddPrimesBelow (zChenGen α x), (1 - gInst q)
        ≤ 1 * ∏ q ∈ oddPrimesBelow (zChenGen α x), (1 - gInst q) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by rw [one_mul, h3]
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : Real.log N ≤ Real.log x :=
    Real.log_le_log (by linarith) (by exact_mod_cast hNx)
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  calc vConst / Real.log x ≤ vConst / Real.log N :=
        div_le_div_of_nonneg_left vConst_pos.le hlN hlogN
    _ ≤ ∏ q ∈ oddPrimesLE N, (1 - gInst q) := V_ge N hN2
    _ ≤ V1 (zChenGen α x) := hle

/-- `V1_zChenGen_ge` at `α = 1/8`. -/
theorem V1_zChenGen8_ge {x : ℕ} (hx : 2 ≤ x) : vConst / Real.log x ≤ V1 (zChenGen (1 / 8) x) :=
  V1_zChenGen_ge (by norm_num) (by norm_num) hx

/-- **Consistency**: `V1_zChenGen_ge` at `α = 1/10` is the frozen `V1_zChen_ge`. -/
theorem V1_zChen_ge_viaGen {x : ℕ} (hx : 2 ≤ x) : vConst / Real.log x ≤ V1 (zChen x) :=
  V1_zChenGen_ge (α := 1 / 10) (by norm_num) (by norm_num) hx

/-! ### The quantitative positivity -/

/-- **The quantitative positivity of the dyadic Chen sum at `(1/8, 3/10)`**, conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`: eventually
`vConst·2e^γ/400 · x/(log x)² ⩽ Σ_p w(2p + 1)`.

**The η budget**, in units of `X₁·V₁(x^{1/8})·E`, `E = 2e^γ`:
* the margin with the grid densities (`chenMarginD8_ge`):
  `2f₀ − ∫ ⩾ 1/100 + 2B`, `B = 6·(1/8)·F₀(2.994)·(½D₀⁸ + D₁⁸)`;
* the sieve side (`chenMainSmall8_combined` at `η = 1/400`):
  `2S₁ − S₂ ⩾ (2f₀ − ∫ − 1/400)`;
* the switched side (`switchedSum8_upper` at `η = 1/800`): `½T₀ + T₁ ⩽ B + 1/800`, so
  `T₀ + 2T₁ ⩽ 2B + 1/400`;
* together `2S₁ − S₂ − T₀ − 2T₁ ⩾ 1/100 − 1/400 − 1/400 = 1/200`.

Then `X₁ ⩾ x/(2 log x)` (`msLogWeightSum_ge_half`) and `V₁(x^{1/8}) ⩾ vConst/log x`
(`V1_zChenGen8_ge`) give `vConst·E/400 · x/(log x)²`: the same constant as the frozen
`dyadicWeighted_ge_quant`. -/
theorem dyadicWeighted8_ge_quant (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * x /
      Real.log x ^ 2 ≤ dyadicWeighted8 x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  filter_upwards [chenMainSmall8_combined hLS hSW (1 / 400) (by norm_num),
    switchedSum8_upper hLS hSW (1 / 800) (by norm_num), eventually_ge_atTop 3]
    with x h12 hT hx3
  have hx2 : 2 ≤ x := by omega
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 / 2 * x / Real.log x ≤ msLogWeightSum x := msLogWeightSum_ge_half x hx2
  have hV : vConst / Real.log x ≤ V1 (zChenGen (1 / 8) x) := V1_zChenGen8_ge hx2
  have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) := mul_nonneg hX0 (V1_pos _).le
  have hXV : vConst * x / (2 * Real.log x ^ 2) ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) := by
    calc vConst * x / (2 * Real.log x ^ 2) =
          (1 / 2 * x / Real.log x) * (vConst / Real.log x) := by field_simp
      _ ≤ msLogWeightSum x * V1 (zChenGen (1 / 8) x) :=
          mul_le_mul hX hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hm := chenMarginD8_ge
  have hdec := dyadicWeighted8_ge x
  set XV := msLogWeightSum x * V1 (zChenGen (1 / 8) x) with hXVdef
  set B := 6 * (1 / 8) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
      (1 / 2 * switchedDensity8 0 + switchedDensity8 1) with hBdef
  set M := 2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (1 / 8)) -
      (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t)
    with hMdef
  have h12' : XV * E * (M - 1 / 400) ≤
      2 * (S1Gen (1 / 8) x : ℝ) - (S2Gen (1 / 8) (3 / 10) x : ℝ) := h12
  have hT' : 1 / 2 * switchedTGen (1 / 8) (3 / 10) 0 x + switchedTGen (1 / 8) (3 / 10) 1 x ≤
      XV * E * (B + 1 / 800) := hT
  have hXVm : XV * E * (1 / 100 + 2 * B) ≤ XV * E * M :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
  have hlow : XV * E / 200 ≤ dyadicWeighted8 x := by
    nlinarith
  have hfin : vConst * E / 400 * x / Real.log x ^ 2 ≤ XV * E / 200 := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E / 200 by positivity)
    calc vConst * E / 400 * x / Real.log x ^ 2 =
          vConst * x / (2 * Real.log x ^ 2) * (E / 200) := by field_simp; ring
      _ ≤ XV * (E / 200) := h
      _ = XV * E / 200 := by ring
  linarith

/-- `dyadicWeighted8_ge_quant` with both obligations discharged (`linearSieve_proved`,
`siegelWalfisz_proved`). Unconditional. -/
theorem dyadicWeighted8_ge_quant_proved :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * x /
      Real.log x ^ 2 ≤ dyadicWeighted8 x :=
  dyadicWeighted8_ge_quant linearSieve_proved siegelWalfisz_proved

end PsiQ2.ChenDyadic8
