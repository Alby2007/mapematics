import PsiQ2.SophieGermain.LowerBound.SwitchedSieve
import PsiQ2.SophieGermain.LowerBound.ChenSmallTerm
import PsiQ2.SophieGermain.LowerBound.ChenDecomposition
import PsiQ2.SophieGermain.LowerBound.ChenExceptionBound

/-!
# The dyadic Chen chain: a `P₂` endpoint for `2p + 1` (Brief 75, WS5)

**Conditional file.** The endpoint assumes `linearSieve_obligation` (GSM 203 p. 202, not
proved), `siegelWalfisz_obligation` (not proved, ineffective) and
`switchedDistribution_obligation` (registered in Brief 75, not proved; to be derived from
Siegel–Walfisz in Brief 76). The analogue of Chen's theorem for `2p + 1` is known; this is
the textbook argument ([MS2017] Appendix A) formalised, not new mathematics, and nothing
here is evidence about Sophie Germain primes (primes `p` with `2p + 1` **prime**). The
frozen `p ⩽ x` chain of Briefs 48–50 (`ConditionalChen`, `chenL3MissingSpan`) is not
touched; this is a separate chain on the dyadic window `x < p ⩽ 2x` of Briefs 71–74.

The chain:
* the support: `p ∈ (x, 2x]` prime with no odd prime factor of `2p + 1` below `x^{1/10}`
  (`S₁`'s set, Brief 74), weights at `z = ⌈x^{1/10}⌉`, `y = ⌈x^{997/3000}⌉`, `N = 4x + 3`;
* the decomposition: `Σ w = 2S₁ − S₂ − T₁ − 2T₂` with the triples counted over the support,
  so `Σ w ⩾ 2S₁ − S₂ − T₁ − 2T₂` with Brief 74's `S₂` and the full switched sums;
* the bounds: `chenMainSmall_combined` (Brief 74) and `switched_upper_normalised`
  (this brief), and the margin with the explicit densities `D_j` (`chenMarginD_ge`);
* the exceptions `q² | 2p + 1`, `q ∈ [z, y)`: at most `(4x + 3)/(z − 1)`, by Brief 48's
  `chenExceptions_card_le` at `2x + 1`;
* positivity, then `chenWeight2_pos_isAlmostPrime` (Brief 50) with `N < z·y³`.
-/

namespace PsiQ2.ChenDyadic

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.SwitchedSieve PsiQ2.ChenPositiveCount
  PsiQ2.ChenMainTerms PsiQ2.ChenSmallTerm

/-! ### The margin with the explicit densities -/

/-- **The margin with `D_j`**: `2f₀(4.99) − ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt −
(6/5)F₀(2.994)(D₀/2 + D₁) ⩾ 1/100`, with `D₀ = 23/40`, `D₁ = 7/5000`. Unconditional: the
rational enclosures of Brief 73 (`sieveSmallF0_ge`, `chenG_integral_lower_le`,
`chenG_integral_upper`). The value is `≈ 0.0102`. -/
theorem chenMarginD_ge :
    (1 : ℝ) / 100 ≤ 2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      6 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        (1 / 2 * switchedDensityBound 0 + switchedDensityBound 1) := by
  have hI : ∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t =
      ∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [chenG_eq, Fu, div_eq_mul_inv]
  have hsplit : ∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.chenG t =
      (∫ t in (1 / 10 : ℝ)..(1 / 5), ChenMargin.chenG t) +
        ∫ t in (1 / 5 : ℝ)..(997 / 3000), ChenMargin.chenG t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (ChenMargin.chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
      (ChenMargin.chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))).symm
  have hJ1 := ChenMargin.chenG_integral_lower_le
  have hJ2 := ChenMargin.chenG_integral_upper
  have hL : Real.log (298103 / 100000) ≤ (109226889 / 100000000 : ℝ) :=
    ChenMargin.log_le_of_le_expPoly (by norm_num) (by norm_num)
      (by norm_num [ChenMargin.expPoly])
  have hf := ChenMargin.sieveSmallF0_ge
  have hl : 2 * (69189560 / 100000000 : ℝ) ≤ Real.log (399 / 100) :=
    ChenMargin.two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [ChenMargin.expPoly])
  have hF : ChenMargin.sieveF0 (2994 / 1000) = 1 / (2994 / 1000) :=
    ChenMargin.sieveF0_of_le (by norm_num)
  have hD0 : switchedDensityBound 0 = 23 / 40 := by simp [switchedDensityBound]
  have hD1 : switchedDensityBound 1 = 7 / 5000 := by simp [switchedDensityBound]
  rw [hI, hsplit, hJ2, hF, hD0, hD1]
  have hf' : 2 * (69189560 / 100000000 : ℝ) / (499 / 100) ≤ ChenMargin.sieveSmallF0 (499 / 100) :=
    le_trans (div_le_div_of_nonneg_right hl (by norm_num)) hf
  have hL' : Real.log (298103 / 100000) / (499 / 100) ≤ (109226889 / 100000000 : ℝ) / (499 / 100) :=
    div_le_div_of_nonneg_right hL (by norm_num)
  norm_num at hf' hL' hJ1 ⊢
  linarith

/-! ### The dyadic support and the weighted sum -/

/-- The dyadic support: `S₁`'s set, the primes `p ∈ (x, 2x]` with no odd prime factor of
`2p + 1` below `x^{1/10}`. -/
noncomputable def dyadicSupport (x : ℕ) : Finset ℕ :=
  (primesIn x).filter fun p => ∀ q ∈ P1 x, ¬ q ∣ 2 * p + 1

theorem card_dyadicSupport (x : ℕ) : (dyadicSupport x).card = S1 x := rfl

/-- **The dyadic weighted sum** `Σ_{p} w(2p + 1)`, Chen's integerised weight at
`z = ⌈x^{1/10}⌉`, `y = ⌈x^{997/3000}⌉`, `N = 4x + 3`. -/
noncomputable def dyadicWeighted (x : ℕ) : ℝ :=
  ∑ p ∈ dyadicSupport x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ)

theorem switchedA_zero_eq (x m : ℕ) :
    switchedA 0 x m = (chenTriplesSmall (zN x) (yN x) (NS x) m).card := by
  simp [switchedA, switchedTriples]

theorem switchedA_one_eq (x m : ℕ) :
    switchedA 1 x m = (chenTriplesLarge (zN x) (yN x) (NS x) m).card := by
  simp [switchedA, switchedTriples]

/-- The small-prime counts over the support sum to Brief 74's `S₂`. -/
theorem sum_smallCount_eq_S2 (x : ℕ) :
    ∑ p ∈ dyadicSupport x, chenSmallCount (zN x) (yN x) (2 * p + 1) = S2 x := by
  set R := primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)) with hR
  have hstep : ∀ p ∈ dyadicSupport x,
      chenSmallCount (zN x) (yN x) (2 * p + 1) = (R.filter fun q => q ∣ 2 * p + 1).card := by
    intro p _
    unfold chenSmallCount
    congr 1
    ext q
    simp only [mem_filter, Nat.mem_primeFactors, hR, mem_primesRange, le_zN_iff, lt_yN_iff, zChen]
    constructor
    · rintro ⟨⟨hq, hqd, -⟩, h1, h2⟩; exact ⟨⟨hq, h1, h2⟩, hqd⟩
    · rintro ⟨⟨hq, h1, h2⟩, hqd⟩; exact ⟨⟨hq, hqd, by omega⟩, h1, h2⟩
  rw [sum_congr rfl hstep]
  unfold S2
  rw [← hR]
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  unfold dyadicSupport
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : ∀ r ∈ P1 x, ¬ r ∣ 2 * p + 1 <;> by_cases h2 : q ∣ 2 * p + 1 <;> simp [h1, h2]

/-- **The decomposition, as an inequality**: `2S₁ − S₂ − T₁ − 2T₂ ⩽ Σ w`, with Brief 74's `S₂`
and the switched sums `T_j` over all of `(x, 2x]`. Unconditional. -/
theorem dyadicWeighted_ge (x : ℕ) :
    2 * (S1 x : ℝ) - (S2 x : ℝ) - switchedT 0 x - 2 * switchedT 1 x ≤ dyadicWeighted x := by
  unfold dyadicWeighted
  simp only [chenWeight2_cast, sum_sub_distrib, sum_const, card_dyadicSupport, nsmul_eq_mul,
    ← mul_sum]
  have hS2 : ∑ p ∈ dyadicSupport x, (chenSmallCount (zN x) (yN x) (2 * p + 1) : ℝ) = S2 x := by
    rw [← Nat.cast_sum, sum_smallCount_eq_S2]
  have hsub : dyadicSupport x ⊆ primesIn x := filter_subset _ _
  have hT0 : ∑ p ∈ dyadicSupport x, ((chenTriplesSmall (zN x) (yN x) (NS x) (2 * p + 1)).card : ℝ) ≤
      switchedT 0 x := by
    unfold switchedT
    simp_rw [switchedA_zero_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hT1 : ∑ p ∈ dyadicSupport x, ((chenTriplesLarge (zN x) (yN x) (NS x) (2 * p + 1)).card : ℝ) ≤
      switchedT 1 x := by
    unfold switchedT
    simp_rw [switchedA_one_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  rw [hS2]
  linarith

/-! ### The exceptions -/

/-- The exceptional support elements: `q² | 2p + 1` for some prime `q ∈ [z, y)`. -/
noncomputable def dyadicExc (x : ℕ) : Finset ℕ :=
  (dyadicSupport x).filter fun p => ∃ q ∈ Ico (zN x) (yN x), q.Prime ∧ q ^ 2 ∣ 2 * p + 1

theorem mem_dyadicSupport {x p : ℕ} :
    p ∈ dyadicSupport x ↔ (x + 1 ≤ p ∧ p < 2 * x + 1 ∧ p.Prime) ∧ ∀ q ∈ P1 x, ¬ q ∣ 2 * p + 1 := by
  simp only [dyadicSupport, primesIn, mem_filter, mem_Ico, and_assoc]

/-- No prime below `zN x` divides `2p + 1` for `p` in the support. -/
theorem zN_le_of_dvd_support {x p r : ℕ} (hp : p ∈ dyadicSupport x) (hr : r.Prime)
    (hrd : r ∣ 2 * p + 1) : zN x ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrz : (r : ℝ) < zChen x := by
    unfold zChen
    exact Nat.lt_ceil.mp hlt
  exact (mem_dyadicSupport.mp hp).2 r (mem_P1.mpr ⟨hr, hr2, hrz⟩) hrd

theorem coprime_sieveProduct {x p : ℕ} (hp : p ∈ dyadicSupport x) :
    (2 * p + 1).Coprime (sieveProduct (zN x)) := by
  refine Nat.coprime_of_dvd fun r hr hrm hrP => ?_
  have hlt : r < zN x := by
    unfold sieveProduct at hrP
    obtain ⟨s, hs, hrs⟩ := hr.prime.exists_mem_finset_dvd hrP
    simp only [mem_filter, mem_range] at hs
    have hrs' : r ∣ s := hrs
    rw [(Nat.prime_dvd_prime_iff_eq hr hs.2).mp hrs']
    exact hs.1
  exact absurd (zN_le_of_dvd_support hp hr hrm) (not_le.mpr hlt)

theorem two_le_zN {x : ℕ} (hx : 2 ≤ x) : 2 ≤ zN x := by
  have hxr : (1 : ℝ) < x := by exact_mod_cast hx
  have h1 : (1 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 10) := Real.one_lt_rpow hxr (by norm_num)
  have : 1 < zN x := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

/-- **The exceptions bound**: at most `(4x + 1)/(zN x − 1)`, by the injection `p ↦ 2p + 1`
into Brief 48's `chenExceptions (2x)`. Unconditional. -/
theorem card_dyadicExc_le {x : ℕ} (hx : 2 ≤ x) :
    ((dyadicExc x).card : ℝ) ≤ (4 * x + 1) / ((zN x : ℝ) - 1) := by
  have hinj : Set.InjOn (fun p : ℕ => 2 * p + 1) (dyadicExc x) := fun a _ b _ h => by
    simp only at h; omega
  have hsub : (dyadicExc x).image (fun p => 2 * p + 1) ⊆ chenExceptions (2 * x) (zN x) (yN x) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hps, hq⟩ := mem_filter.mp hp
    have hps' := mem_dyadicSupport.mp hps
    rw [mem_chenExceptions, mem_filter]
    refine ⟨⟨?_, coprime_sieveProduct hps⟩, hq⟩
    unfold sgChenValues
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hps'.1.2.2⟩, rfl⟩
  have hc : (dyadicExc x).card ≤ (chenExceptions (2 * x) (zN x) (yN x)).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hb := chenExceptions_card_le (2 * x) (zN x) (yN x) (two_le_zN hx)
  calc ((dyadicExc x).card : ℝ) ≤ (chenExceptions (2 * x) (zN x) (yN x)).card := by
        exact_mod_cast hc
    _ ≤ (2 * ((2 * x : ℕ) : ℝ) + 1) / ((zN x : ℝ) - 1) := hb
    _ = (4 * x + 1) / ((zN x : ℝ) - 1) := by push_cast; ring

/-- The exceptions are negligible: for `K > 0`, eventually
`2(4x + 1)/(zN x − 1) < K·x/(log x)²`. -/
theorem exc_small {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, 2 * (4 * (x : ℝ) + 1) / ((zN x : ℝ) - 1) < K * x / Real.log x ^ 2 := by
  set c := min 1 (K / 40) with hcdef
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcK : c ≤ K / 40 := min_le_right _ _
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_le_mul_rpow hc (show (0 : ℝ) < 1 / 20 by norm_num),
    hpow.eventually_ge_atTop 2, eventually_ge_atTop 3] with x hlog hw hx3
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  set w := (x : ℝ) ^ ((1 : ℝ) / 20) with hwdef
  have hw0 : 0 < w := by linarith
  have hw2 : (x : ℝ) ^ ((1 : ℝ) / 10) = w ^ 2 := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hz : w ^ 2 ≤ (zN x : ℝ) := hw2 ▸ Nat.le_ceil _
  have hzw : w ^ 2 / 2 ≤ (zN x : ℝ) - 1 := by nlinarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : Real.log x ^ 2 ≤ c ^ 2 * w ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hlog 2
  have hB : 0 < (zN x : ℝ) - 1 := lt_of_lt_of_le (by positivity) hzw
  rw [div_lt_div_iff₀ hB (by positivity)]
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have h1 : 2 * (4 * (x : ℝ) + 1) * Real.log x ^ 2 ≤ 10 * x * (c ^ 2 * w ^ 2) := by
    have : 2 * (4 * (x : ℝ) + 1) ≤ 10 * x := by linarith
    calc 2 * (4 * (x : ℝ) + 1) * Real.log x ^ 2 ≤ 10 * x * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 10 * x * (c ^ 2 * w ^ 2) := mul_le_mul_of_nonneg_left hL (by positivity)
  have h2 : 20 * x * (c ^ 2 * w ^ 2) ≤ K * x * ((zN x : ℝ) - 1) := by
    have hK40 : 40 * c ^ 2 ≤ K := by linarith
    calc 20 * x * (c ^ 2 * w ^ 2) = (40 * c ^ 2) * x * (w ^ 2 / 2) := by ring
      _ ≤ K * x * ((zN x : ℝ) - 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hK40 (by positivity)) hzw
            (by positivity) (by positivity)
  have h3 : 0 < 10 * (x : ℝ) * (c ^ 2 * w ^ 2) := by positivity
  linarith

/-! ### Positivity -/

/-- `V₁(x^{1/10}) ⩾ c₀/log x` for `x ⩾ 2`, from Brief 72's `V_ge`. Unconditional. -/
theorem V1_zChen_ge {x : ℕ} (hx : 2 ≤ x) : vConst / Real.log x ≤ V1 (zChen x) := by
  set N := ⌈zChen x⌉₊ with hN
  have hxr : (1 : ℝ) < x := by exact_mod_cast hx
  have hN2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < zChen x := Real.one_lt_rpow hxr (by norm_num)
    have : 1 < N := Nat.lt_ceil.mpr (by exact_mod_cast h1)
    omega
  have hNx : N ≤ x := Nat.ceil_le.mpr (by
    unfold zChen
    calc (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hxr.le (by norm_num)
      _ = x := Real.rpow_one _)
  have hsub : oddPrimesBelow (zChen x) ⊆ oddPrimesLE N := by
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
  have hle : ∏ q ∈ oddPrimesLE N, (1 - gInst q) ≤ V1 (zChen x) := by
    rw [← prod_sdiff hsub]
    unfold V1
    have h1 : ∏ q ∈ oddPrimesLE N \ oddPrimesBelow (zChen x), (1 - gInst q) ≤ 1 :=
      prod_le_one₀ (fun q hq => (hfac q (mem_sdiff.mp hq).1).1)
        (fun q hq => (hfac q (mem_sdiff.mp hq).1).2)
    have h2 : 0 ≤ ∏ q ∈ oddPrimesBelow (zChen x), (1 - gInst q) :=
      prod_nonneg fun q hq => (hfac q (hsub hq)).1
    have h3 : ∏ q ∈ oddPrimesBelow (zChen x), (1 - gInst q) =
        ∏ q ∈ oddPrimesBelow (zChen x), (1 - 1 / ((q : ℝ) - 1)) := rfl
    calc (∏ q ∈ oddPrimesLE N \ oddPrimesBelow (zChen x), (1 - gInst q)) *
          ∏ q ∈ oddPrimesBelow (zChen x), (1 - gInst q)
        ≤ 1 * ∏ q ∈ oddPrimesBelow (zChen x), (1 - gInst q) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by rw [one_mul, h3]
  have hlogN : Real.log N ≤ Real.log x :=
    Real.log_le_log (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
                        linarith) (by exact_mod_cast hNx)
  have hlN : 0 < Real.log N := Real.log_pos (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
                                                linarith)
  calc vConst / Real.log x ≤ vConst / Real.log N :=
        div_le_div_of_nonneg_left vConst_pos.le hlN hlogN
    _ ≤ ∏ q ∈ oddPrimesLE N, (1 - gInst q) := V_ge N hN2
    _ ≤ V1 (zChen x) := hle

/-- **Positivity of the dyadic Chen sum beyond the exceptions**, conditional on
`linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`.
Eventually `2·#(exceptions) < Σ_p w(2p + 1)`.

The η budget: from the margin `E·m_D ⩾ E/100` (`chenMarginD_ge`, `E = 2e^γ`) the main and
small terms lose `E/400` and the three switched bounds `3·E/1200 = E/400`, leaving
`E/200`, so the sum is at least `X₁·V₁·E/200 ⩾ c₀·E·x/(400 (log x)²)`. -/
theorem dyadic_positive (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ᶠ x : ℕ in atTop, 2 * ((dyadicExc x).card : ℝ) < dyadicWeighted x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  have hK : 0 < vConst * E / 400 := by have := vConst_pos; positivity
  filter_upwards [chenMainSmall_combined hLS hSW (1 / 400) (by norm_num),
    switched_upper_normalised hLS hSW hSD 0 (E / 1200) (by positivity),
    switched_upper_normalised hLS hSW hSD 1 (E / 1200) (by positivity),
    exc_small hK, eventually_ge_atTop 3] with x h12 hT0 hT1 hexc hx3
  have hx2 : 2 ≤ x := by omega
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 / 2 * x / Real.log x ≤ msLogWeightSum x := msLogWeightSum_ge_half x hx2
  have hV : vConst / Real.log x ≤ V1 (zChen x) := V1_zChen_ge hx2
  have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChen x) := mul_nonneg hX0 (V1_pos _).le
  have hXV : vConst * x / (2 * Real.log x ^ 2) ≤ msLogWeightSum x * V1 (zChen x) := by
    calc vConst * x / (2 * Real.log x ^ 2) = (1 / 2 * x / Real.log x) * (vConst / Real.log x) := by
          field_simp
      _ ≤ msLogWeightSum x * V1 (zChen x) :=
          mul_le_mul hX hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hm := chenMarginD_ge
  have hdec := dyadicWeighted_ge x
  set XV := msLogWeightSum x * V1 (zChen x) with hXVdef
  set m := 2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      6 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        (1 / 2 * switchedDensityBound 0 + switchedDensityBound 1) with hmdef
  have hlow : XV * E / 200 ≤ dyadicWeighted x := by
    have hXVm : XV * E * (1 / 100) ≤ XV * E * m :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
    have hT0' : switchedT 0 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        switchedDensityBound 0) + E / 1200) := hT0
    have hT1' : switchedT 1 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        switchedDensityBound 1) + E / 1200) := hT1
    have h12' : XV * E * (2 * ChenMargin.sieveSmallF0 (499 / 100) -
        (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
        1 / 400) ≤ 2 * (S1 x : ℝ) - (S2 x : ℝ) := h12
    rw [hmdef] at hXVm
    linarith
  have hexc' : 2 * ((dyadicExc x).card : ℝ) ≤ 2 * (4 * (x : ℝ) + 1) / ((zN x : ℝ) - 1) := by
    have := card_dyadicExc_le hx2
    rw [mul_div_assoc]
    linarith
  have hfin : vConst * E / 400 * x / Real.log x ^ 2 ≤ XV * E / 200 := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E / 200 by positivity)
    calc vConst * E / 400 * x / Real.log x ^ 2 = vConst * x / (2 * Real.log x ^ 2) * (E / 200) := by
          field_simp; ring
      _ ≤ XV * (E / 200) := h
      _ = XV * E / 200 := by ring
  linarith

/-! ### The endpoint -/

theorem NS_lt_zN_mul_yN_cube :
    ∀ᶠ x : ℕ in atTop, NS x < zN x * yN x ^ 3 := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hz : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ zN x := Nat.le_ceil _
  have hy : (x : ℝ) ^ ((997 : ℝ) / 3000) ≤ yN x := Nat.le_ceil _
  have h1 : (x : ℝ) ^ ((1 : ℝ) / 10 + 997 / 3000) ≤ ((zN x * yN x : ℕ) : ℝ) := by
    rw [Real.rpow_add' hx0 (by norm_num), Nat.cast_mul]
    exact mul_le_mul hz hy (by positivity) (Nat.cast_nonneg _)
  have h := four_mul_add_three_lt_of hx1 h4 h1 hy (by norm_num)
  have : ((NS x : ℕ) : ℝ) < ((zN x * yN x ^ 3 : ℕ) : ℝ) := by
    unfold NS
    push_cast at h ⊢
    calc 4 * (x : ℝ) + 3 < (zN x : ℝ) * yN x * yN x ^ 2 := h
      _ = (zN x : ℝ) * yN x ^ 3 := by ring
  exact_mod_cast this

/-- **A `P₂` endpoint for `2p + 1`**: infinitely many primes `p` with `2p + 1` a product of
at most two primes, **conditional** on `linearSieve_obligation` (GSM 203 p. 202, not proved
here), `siegelWalfisz_obligation` (not proved here, ineffective) and
`switchedDistribution_obligation` (registered in Brief 75, not proved here; to be derived
from Siegel–Walfisz in Brief 76).

Chen's argument ([MS2017] Appendix A) on the dyadic window `x < p ⩽ 2x`: the weighted sum
`Σ w(2p + 1)` exceeds twice the number of exceptions `q² | 2p + 1` (`dyadic_positive`), so
some non-exceptional `p` has positive weight, and Brief 50's
`chenWeight2_pos_isAlmostPrime` makes `2p + 1` a `P₂`. The analogue of Chen's theorem for
`2p + 1` is known; this is the textbook argument formalised, not new. It is **not** a
statement about Sophie Germain primes (`2p + 1` prime) and not evidence for their
infinitude; the Brun survivor bound remains the project's only unconditional lower-bound
result. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_linearSieve
    (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  intro P₀
  obtain ⟨x, hpos, hN, hxP, hx2⟩ := ((dyadic_positive hLS hSW hSD).and
    (NS_lt_zN_mul_yN_cube.and ((eventually_ge_atTop P₀).and (eventually_ge_atTop 2)))).exists
  -- some non-exceptional support element has positive weight
  have hsplit : dyadicWeighted x =
      ∑ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
        (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) +
      ∑ p ∈ dyadicExc x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) := by
    unfold dyadicWeighted
    rw [← sum_filter_add_sum_filter_not (dyadicSupport x) (fun p => p ∉ dyadicExc x)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, not_not, dyadicExc]
    tauto
  have hexcle : ∑ p ∈ dyadicExc x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) ≤
      2 * ((dyadicExc x).card : ℝ) := by
    calc ∑ p ∈ dyadicExc x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ)
        ≤ ∑ _p ∈ dyadicExc x, (2 : ℝ) := sum_le_sum fun p _ => by
          exact_mod_cast chenWeight2_le_two _ _ _ _
      _ = 2 * ((dyadicExc x).card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
  have hgood : 0 < ∑ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
      (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) := by linarith
  obtain ⟨p, hp, hw⟩ : ∃ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
      (0 : ℝ) < chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) :=
    exists_lt_of_sum_lt (by simpa using hgood)
  obtain ⟨hps, hpne⟩ := mem_filter.mp hp
  have hps' := mem_dyadicSupport.mp hps
  refine ⟨p, by omega, hps'.1.2.2, ?_⟩
  refine chenWeight2_pos_isAlmostPrime (zN_le_yN x (by omega)) hN ?_ (by omega)
    (fun r hr hrd => zN_le_of_dvd_support hps hr hrd) ?_ (by exact_mod_cast hw)
  · unfold NS; omega
  · intro r hr hz hy hsq
    exact hpne (mem_filter.mpr ⟨hps, r, mem_Ico.mpr ⟨hz, hy⟩, hr, hsq⟩)

end PsiQ2.ChenDyadic
