import PsiQ2.SophieGermain.LowerBound.ChenCount8

/-!
# The Chen assembly for general exponents, with the margin budget as a parameter (Brief 102, WS1)

Brief 100 assembled Chen's argument at `(α, β) = (1/8, 3/10)` with the budget `1/100`
(`ChenDyadic8.lean`, `ChenException8.lean`, `ChenCount8.lean`). This file proves the same
chain **once** for admissible `(α, β)` and any budget `c > 0`, so that an instance needs only
its own numerics:

* `dyadicSupportGen`, `dyadicWeightedGen`, `dyadicWeightedGen_ge`: the decomposition
  `2S₁ − S₂ − T₀ − 2T₁ ⩽ Σ w`, unconditional;
* `NS_lt_zGen_mul_yGen_cubeGen`: `4x + 3 < z·y³` eventually, from `201/200 ⩽ α + 3β`;
* `dyadicExcGen`, `card_dyadicExcGen_le`, `excGen_small`: the exceptions, negligible for
  every `α > 0`;
* `switchedWGen_ge_gen`: the lower bound `W_j ⩾ c·x/log x` from Brief 75's boxes, for
  `α ⩽ 1/5` and `1/4 ⩽ β ⩽ 1995/6000`;
* `switchedSumGen_upper`: `½T₀ + T₁` from per-instance density bounds `D_j`;
* `dyadicWeightedGen_ge_quant`: with the margin inequality
  `c + 2·6α·F₀(6θ)·(½D₀ + D₁) ⩽ 2f₀(θ/α) − ∫_α^β F₀((θ − t)/α)/t dt` (doubled units),
  eventually `vConst·2e^γ·c/4 · x/(log x)² ⩽ Σ w`;
* **`chenCountGen_lower_of`**: eventually at least
  `(c/(1/100))·vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2`
  and every prime factor of `2p + 1` at least `X^α`;
* `chenCount8_lower_of_gen`: Brief 100's `chenCount8_lower_of` statement, derived from the
  general theorem at `(1/8, 3/10, c = 1/100)` — the check that this is the chain Brief 100
  proved.

**The proportionality.** The budget enters linearly: the η budget takes `c/4` on the sieve
side and `c/8` on each switched sum, leaving `c/2` in units of `X₁·V₁·2e^γ`; with
`X₁ ⩾ x/(2 log x)`, `V₁ ⩾ vConst/log x` and the exceptions taking half, the count's
constant is `vConst·2e^γ·c/16 = (c/(1/100))·K`, `K = vConst·2e^γ/1600`.

Conditional on `linearSieve_obligation` and `siegelWalfisz_obligation` where stated; both
are proved in the library. No frozen file is edited. Nothing here concerns `2p + 1` prime.
-/

namespace PsiQ2.ChenAssemblyGen

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms
  PsiQ2.ChenParamsGen PsiQ2.ChenMainTermsGen PsiQ2.ChenSmallTermGen
  PsiQ2.SwitchedDistributionGen PsiQ2.SwitchedSieveGen PsiQ2.ChenCount PsiQ2.ChenDyadic8

/-! ### The support and the weighted sum -/

/-- The dyadic support at `x^α`: the primes `p ∈ (x, 2x]` with no odd prime factor of
`2p + 1` below `x^α` (`S1Gen α`'s set). -/
noncomputable def dyadicSupportGen (α : ℝ) (x : ℕ) : Finset ℕ :=
  (primesIn x).filter fun p => ∀ q ∈ P1Gen α x, ¬ q ∣ 2 * p + 1

theorem card_dyadicSupportGen (α : ℝ) (x : ℕ) : (dyadicSupportGen α x).card = S1Gen α x := rfl

/-- **The dyadic weighted sum at `(α, β)`**: `Σ_p w(2p + 1)` with Chen's integerised weight at
`z = ⌈x^α⌉`, `y = ⌈x^β⌉`, `N = 4x + 3`. -/
noncomputable def dyadicWeightedGen (α β : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ dyadicSupportGen α x, (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ)

theorem mem_dyadicSupportGen {α : ℝ} {x p : ℕ} :
    p ∈ dyadicSupportGen α x ↔
      (x + 1 ≤ p ∧ p < 2 * x + 1 ∧ p.Prime) ∧ ∀ q ∈ P1Gen α x, ¬ q ∣ 2 * p + 1 := by
  simp only [dyadicSupportGen, primesIn, mem_filter, mem_Ico, and_assoc]

theorem switchedAGen_zero_eq (α β : ℝ) (x m : ℕ) :
    switchedAGen α β 0 x m = (chenTriplesSmall (zGen α x) (yGen β x) (NS x) m).card := by
  simp [switchedAGen, switchedTriplesGen]

theorem switchedAGen_one_eq (α β : ℝ) (x m : ℕ) :
    switchedAGen α β 1 x m = (chenTriplesLarge (zGen α x) (yGen β x) (NS x) m).card := by
  simp [switchedAGen, switchedTriplesGen]

/-- The small-prime counts over the support sum to `S2Gen α β`. -/
theorem sum_smallCount_eq_S2Gen (α β : ℝ) (x : ℕ) :
    ∑ p ∈ dyadicSupportGen α x, chenSmallCount (zGen α x) (yGen β x) (2 * p + 1) =
      S2Gen α β x := by
  set R := primesRange (zChenGen α x) ((x : ℝ) ^ β) with hR
  have hstep : ∀ p ∈ dyadicSupportGen α x,
      chenSmallCount (zGen α x) (yGen β x) (2 * p + 1) =
        (R.filter fun q => q ∣ 2 * p + 1).card := by
    intro p _
    unfold chenSmallCount
    congr 1
    ext q
    simp only [mem_filter, Nat.mem_primeFactors, hR, mem_primesRange, le_zGen_iff, lt_yGen_iff,
      zChenGen]
    constructor
    · rintro ⟨⟨hq, hqd, -⟩, h1, h2⟩
      exact ⟨⟨hq, h1, h2⟩, hqd⟩
    · rintro ⟨⟨hq, h1, h2⟩, hqd⟩
      exact ⟨⟨hq, hqd, by omega⟩, h1, h2⟩
  rw [sum_congr rfl hstep]
  unfold S2Gen
  rw [← hR]
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  unfold dyadicSupportGen
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : ∀ r ∈ P1Gen α x, ¬ r ∣ 2 * p + 1 <;> by_cases h2 : q ∣ 2 * p + 1 <;>
    simp [h1, h2]

/-- **The decomposition, as an inequality, at `(α, β)`**: `2S₁ − S₂ − T₀ − 2T₁ ⩽ Σ w`.
Unconditional; `dyadicWeighted8_ge` with general exponents. -/
theorem dyadicWeightedGen_ge (α β : ℝ) (x : ℕ) :
    2 * (S1Gen α x : ℝ) - (S2Gen α β x : ℝ) -
        switchedTGen α β 0 x - 2 * switchedTGen α β 1 x ≤ dyadicWeightedGen α β x := by
  unfold dyadicWeightedGen
  simp only [chenWeight2_cast, sum_sub_distrib, sum_const, card_dyadicSupportGen, nsmul_eq_mul,
    ← mul_sum]
  have hS2 : ∑ p ∈ dyadicSupportGen α x,
      (chenSmallCount (zGen α x) (yGen β x) (2 * p + 1) : ℝ) = S2Gen α β x := by
    rw [← Nat.cast_sum, sum_smallCount_eq_S2Gen]
  have hsub : dyadicSupportGen α x ⊆ primesIn x := filter_subset _ _
  have hT0 : ∑ p ∈ dyadicSupportGen α x,
      ((chenTriplesSmall (zGen α x) (yGen β x) (NS x) (2 * p + 1)).card : ℝ) ≤
        switchedTGen α β 0 x := by
    unfold switchedTGen
    simp_rw [switchedAGen_zero_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hT1 : ∑ p ∈ dyadicSupportGen α x,
      ((chenTriplesLarge (zGen α x) (yGen β x) (NS x) (2 * p + 1)).card : ℝ) ≤
        switchedTGen α β 1 x := by
    unfold switchedTGen
    simp_rw [switchedAGen_one_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  rw [hS2]
  linarith

/-! ### The numerology -/

/-- `4x + 3 < z·y³` eventually, at `z = ⌈x^α⌉`, `y = ⌈x^β⌉`, from `201/200 ⩽ α + 3β`
(through the frozen `four_mul_add_three_lt_of` with exponents `α + β` and `β`). -/
theorem NS_lt_zGen_mul_yGen_cubeGen {α β : ℝ} (hα : 0 < α)
    (hnum : 201 / 200 ≤ α + 3 * β) :
    ∀ᶠ x : ℕ in atTop, NS x < zGen α x * yGen β x ^ 3 := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hz : (x : ℝ) ^ α ≤ zGen α x := Nat.le_ceil _
  have hy : (x : ℝ) ^ β ≤ yGen β x := Nat.le_ceil _
  have h1 : (x : ℝ) ^ (α + β) ≤ ((zGen α x * yGen β x : ℕ) : ℝ) := by
    rw [Real.rpow_add' hx0 (by linarith), Nat.cast_mul]
    exact mul_le_mul hz hy (by positivity) (Nat.cast_nonneg _)
  have h := four_mul_add_three_lt_of hx1 h4 h1 hy (by linarith)
  have : ((NS x : ℕ) : ℝ) < ((zGen α x * yGen β x ^ 3 : ℕ) : ℝ) := by
    unfold NS
    push_cast at h ⊢
    calc 4 * (x : ℝ) + 3 < (zGen α x : ℝ) * yGen β x * yGen β x ^ 2 := h
      _ = (zGen α x : ℝ) * yGen β x ^ 3 := by ring
  exact_mod_cast this

/-! ### The exceptional set -/

/-- **The exceptions at `(α, β)`**: the support primes `p` with `q² | 2p + 1` for some prime
`q ∈ [⌈x^α⌉, ⌈x^β⌉)`. -/
noncomputable def dyadicExcGen (α β : ℝ) (x : ℕ) : Finset ℕ :=
  (dyadicSupportGen α x).filter fun p =>
    ∃ q ∈ Ico (zGen α x) (yGen β x), q.Prime ∧ q ^ 2 ∣ 2 * p + 1

/-- No prime below `⌈x^α⌉` divides `2p + 1` for `p` in the support. -/
theorem zGen_le_of_dvd_supportGen {α : ℝ} {x p r : ℕ} (hp : p ∈ dyadicSupportGen α x)
    (hr : r.Prime) (hrd : r ∣ 2 * p + 1) : zGen α x ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrz : (r : ℝ) < zChenGen α x := by
    unfold zChenGen
    exact Nat.lt_ceil.mp hlt
  exact (mem_dyadicSupportGen.mp hp).2 r (mem_P1Gen.mpr ⟨hr, hr2, hrz⟩) hrd

/-- A prime factor of `2p + 1`, `p` in the support, is at least `x^α`. -/
theorem rpow_le_of_dvd_supportGen {α : ℝ} {x p r : ℕ} (hp : p ∈ dyadicSupportGen α x)
    (hr : r.Prime) (hrd : r ∣ 2 * p + 1) : (x : ℝ) ^ α ≤ r := by
  have hz : (x : ℝ) ^ α ≤ zGen α x := Nat.le_ceil _
  have hzr : (zGen α x : ℝ) ≤ r := by exact_mod_cast zGen_le_of_dvd_supportGen hp hr hrd
  linarith

theorem coprime_sieveProductGen {α : ℝ} {x p : ℕ} (hp : p ∈ dyadicSupportGen α x) :
    (2 * p + 1).Coprime (sieveProduct (zGen α x)) := by
  refine Nat.coprime_of_dvd fun r hr hrm hrP => ?_
  have hlt : r < zGen α x := by
    unfold sieveProduct at hrP
    obtain ⟨s, hs, hrs⟩ := hr.prime.exists_mem_finset_dvd hrP
    simp only [mem_filter, mem_range] at hs
    have hrs' : r ∣ s := hrs
    rw [(Nat.prime_dvd_prime_iff_eq hr hs.2).mp hrs']
    exact hs.1
  exact absurd (zGen_le_of_dvd_supportGen hp hr hrm) (not_le.mpr hlt)

theorem two_le_zGen {α : ℝ} (hα : 0 < α) {x : ℕ} (hx : 2 ≤ x) : 2 ≤ zGen α x := by
  have hxr : (1 : ℝ) < x := by exact_mod_cast hx
  have h1 : (1 : ℝ) < (x : ℝ) ^ α := Real.one_lt_rpow hxr hα
  have : 1 < zGen α x := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

/-- **The exceptional-set bound at `x^α`**: for `x ⩾ 2` and `α > 0`,
`#dyadicExcGen x ⩽ (4x + 1)/(⌈x^α⌉ − 1)`, by the injection `p ↦ 2p + 1` into Brief 48's
`chenExceptions (2x)`. Unconditional; no sieve input. -/
theorem card_dyadicExcGen_le {α β : ℝ} (hα : 0 < α) {x : ℕ} (hx : 2 ≤ x) :
    ((dyadicExcGen α β x).card : ℝ) ≤ (4 * x + 1) / ((zGen α x : ℝ) - 1) := by
  have hinj : Set.InjOn (fun p : ℕ => 2 * p + 1) (dyadicExcGen α β x) := fun a _ b _ h => by
    simp only at h; omega
  have hsub : (dyadicExcGen α β x).image (fun p => 2 * p + 1) ⊆
      chenExceptions (2 * x) (zGen α x) (yGen β x) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hps, hq⟩ := mem_filter.mp hp
    have hps' := mem_dyadicSupportGen.mp hps
    rw [mem_chenExceptions, mem_filter]
    refine ⟨⟨?_, coprime_sieveProductGen hps⟩, hq⟩
    unfold sgChenValues
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hps'.1.2.2⟩, rfl⟩
  have hc : (dyadicExcGen α β x).card ≤ (chenExceptions (2 * x) (zGen α x) (yGen β x)).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hb := chenExceptions_card_le (2 * x) (zGen α x) (yGen β x) (two_le_zGen hα hx)
  calc ((dyadicExcGen α β x).card : ℝ)
      ≤ (chenExceptions (2 * x) (zGen α x) (yGen β x)).card := by exact_mod_cast hc
    _ ≤ (2 * ((2 * x : ℕ) : ℝ) + 1) / ((zGen α x : ℝ) - 1) := hb
    _ = (4 * x + 1) / ((zGen α x : ℝ) - 1) := by push_cast; ring

/-- The bound of `card_dyadicExcGen_le`, doubled, is negligible: for `K > 0` and `α > 0`,
eventually `2(4x + 1)/(⌈x^α⌉ − 1) < K·x/(log x)²`. The proof of `exc8_bound_small` with
`w = x^{α/2}`. -/
theorem excGen_bound_small {α : ℝ} (hα : 0 < α) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop,
      2 * (4 * (x : ℝ) + 1) / ((zGen α x : ℝ) - 1) < K * x / Real.log x ^ 2 := by
  set c := min 1 (K / 40) with hcdef
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hcK : c ≤ K / 40 := min_le_right _ _
  have hc1 : c ≤ 1 := min_le_left _ _
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ (α / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_le_mul_rpow hc (show (0 : ℝ) < α / 2 by positivity),
    hpow.eventually_ge_atTop 2, eventually_ge_atTop 3] with x hlog hw hx3
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  set w := (x : ℝ) ^ (α / 2) with hwdef
  have hw0 : 0 < w := by linarith
  have hw2 : (x : ℝ) ^ α = w ^ 2 := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hz : w ^ 2 ≤ (zGen α x : ℝ) := hw2 ▸ Nat.le_ceil _
  have hzw : w ^ 2 / 2 ≤ (zGen α x : ℝ) - 1 := by nlinarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : Real.log x ^ 2 ≤ c ^ 2 * w ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hlog 2
  have hB : 0 < (zGen α x : ℝ) - 1 := lt_of_lt_of_le (by positivity) hzw
  rw [div_lt_div_iff₀ hB (by positivity)]
  have h1 : 2 * (4 * (x : ℝ) + 1) * Real.log x ^ 2 ≤ 10 * x * (c ^ 2 * w ^ 2) := by
    have : 2 * (4 * (x : ℝ) + 1) ≤ 10 * x := by linarith
    calc 2 * (4 * (x : ℝ) + 1) * Real.log x ^ 2 ≤ 10 * x * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 10 * x * (c ^ 2 * w ^ 2) := mul_le_mul_of_nonneg_left hL (by positivity)
  have h2 : 20 * x * (c ^ 2 * w ^ 2) ≤ K * x * ((zGen α x : ℝ) - 1) := by
    have hc2 : c ^ 2 ≤ c := by nlinarith
    have hK40 : 40 * c ^ 2 ≤ K := by linarith
    calc 20 * x * (c ^ 2 * w ^ 2) = (40 * c ^ 2) * x * (w ^ 2 / 2) := by ring
      _ ≤ K * x * ((zGen α x : ℝ) - 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hK40 (by positivity)) hzw
            (by positivity) (by positivity)
  have h3 : 0 < 10 * (x : ℝ) * (c ^ 2 * w ^ 2) := by positivity
  linarith

/-- **The exceptions are negligible at `x^α`**, `α > 0`: for every `K > 0`, eventually
`#dyadicExcGen x ⩽ K·x/(log x)²`. Unconditional. -/
theorem excGen_small {α β : ℝ} (hα : 0 < α) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ((dyadicExcGen α β x).card : ℝ) ≤ K * x / Real.log x ^ 2 := by
  filter_upwards [excGen_bound_small hα hK, eventually_ge_atTop 2] with x h hx2
  have hb := card_dyadicExcGen_le (β := β) hα hx2
  have hz : (2 : ℝ) ≤ zGen α x := by exact_mod_cast two_le_zGen hα hx2
  have h2 : 2 * (4 * (x : ℝ) + 1) / ((zGen α x : ℝ) - 1) =
      2 * ((4 * (x : ℝ) + 1) / ((zGen α x : ℝ) - 1)) := by ring
  have hpos : 0 ≤ (4 * (x : ℝ) + 1) / ((zGen α x : ℝ) - 1) :=
    div_nonneg (by positivity) (by linarith)
  linarith

/-! ### The counting lemma -/

theorem dyadicWeightedGen_split (α β : ℝ) (x : ℕ) :
    dyadicWeightedGen α β x =
      ∑ p ∈ (dyadicSupportGen α x).filter (fun p => p ∉ dyadicExcGen α β x),
        (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ) +
      ∑ p ∈ dyadicExcGen α β x, (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ) := by
  unfold dyadicWeightedGen
  rw [← sum_filter_add_sum_filter_not (dyadicSupportGen α x) (fun p => p ∉ dyadicExcGen α β x)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, not_not, dyadicExcGen]
  tauto

theorem sum_excGen_le (α β : ℝ) (x : ℕ) :
    ∑ p ∈ dyadicExcGen α β x, (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ) ≤
      2 * ((dyadicExcGen α β x).card : ℝ) := by
  calc ∑ p ∈ dyadicExcGen α β x, (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ)
      ≤ ∑ _p ∈ dyadicExcGen α β x, (2 : ℝ) := sum_le_sum fun p _ => by
        exact_mod_cast chenWeight2_le_two _ _ _ _
    _ = 2 * ((dyadicExcGen α β x).card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring

/-- The non-exceptional support elements of positive weight. -/
noncomputable def goodPosGen (α β : ℝ) (x : ℕ) : Finset ℕ :=
  ((dyadicSupportGen α x).filter (fun p => p ∉ dyadicExcGen α β x)).filter
    fun p => (0 : ℝ) < chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1)

theorem sum_goodGen_le (α β : ℝ) (x : ℕ) :
    ∑ p ∈ (dyadicSupportGen α x).filter (fun p => p ∉ dyadicExcGen α β x),
        (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ) ≤
      2 * ((goodPosGen α β x).card : ℝ) := by
  calc ∑ p ∈ (dyadicSupportGen α x).filter (fun p => p ∉ dyadicExcGen α β x),
        (chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1) : ℝ)
      ≤ ∑ p ∈ (dyadicSupportGen α x).filter (fun p => p ∉ dyadicExcGen α β x),
          (if (0 : ℝ) < chenWeight2 (zGen α x) (yGen β x) (NS x) (2 * p + 1)
            then (2 : ℝ) else 0) :=
        sum_le_sum fun p _ => weight_le_two_ite _ _ _ _
    _ = 2 * ((goodPosGen α β x).card : ℝ) := by
        rw [goodPosGen, ← sum_filter, sum_const, nsmul_eq_mul]; ring

open scoped Classical in
/-- Every non-exceptional support element of positive weight is counted. -/
theorem goodPosGen_subset {α β : ℝ} (hαβ : α ≤ β) {x : ℕ} (hx : 2 ≤ x)
    (hN : NS x < zGen α x * yGen β x ^ 3) :
    goodPosGen α β x ⊆
      (Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ α ≤ r := by
  intro p hp
  obtain ⟨hp1, hw⟩ := mem_filter.mp hp
  obtain ⟨hps, hpne⟩ := mem_filter.mp hp1
  have hps' := mem_dyadicSupportGen.mp hps
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hps'.1.2.2, ?_,
    fun r hr hrd => rpow_le_of_dvd_supportGen hps hr hrd⟩
  refine chenWeight2_pos_isAlmostPrime
    (SwitchedBVGen.zGen_le_yGen hαβ (by omega)) hN ?_ (by omega)
    (fun r hr hrd => zGen_le_of_dvd_supportGen hps hr hrd) ?_ (by exact_mod_cast hw)
  · unfold NS; omega
  · intro r hr hz hy hsq
    exact hpne (mem_filter.mpr ⟨hps, r, mem_Ico.mpr ⟨hz, hy⟩, hr, hsq⟩)

open scoped Classical in
/-- **The counting lemma at `x^α`**: for `x ⩾ 2` with `N < z·y³`,
`(Σ_p w(2p + 1) − 2·#exceptions)/2` is at most the number of primes `p ∈ (x, 2x]` with
`Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `x^α`. Unconditional. -/
theorem dyadicWeightedGen_sub_exc_le {α β : ℝ} (hαβ : α ≤ β) {x : ℕ} (hx : 2 ≤ x)
    (hN : NS x < zGen α x * yGen β x ^ 3) :
    (dyadicWeightedGen α β x - 2 * ((dyadicExcGen α β x).card : ℝ)) / 2 ≤
      (((Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ α ≤ r).card : ℝ) := by
  have hsplit := dyadicWeightedGen_split α β x
  have he := sum_excGen_le α β x
  have hg := sum_goodGen_le α β x
  have hc : ((goodPosGen α β x).card : ℝ) ≤
      (((Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ α ≤ r).card : ℝ) := by
    exact_mod_cast card_le_card (goodPosGen_subset hαβ hx hN)
  linarith

/-! ### The switched side -/

/-- Brief 75's `T₁` box `[x^{1/5}, x^{1/4}) × [x^{17/50}, x^{9/25})` lies in `T₁` at `(α, β)`
for `α ⩽ 1/5` and `1/4 ⩽ β ⩽ 17/50`. -/
theorem box_mem_zero_gen {α β : ℝ} (hα : α ≤ 1 / 5) (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 17 / 50) :
    ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box0a x 0, ∀ p₂ ∈ piece box0b x 0,
      ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriplesGen α β 0 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box0a, box0b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box0a, box0b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  rw [mem_switchedTriplesGen_zero_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx hα).trans hl1,
    hu1.trans_le (rpow_le_of_le_exp hx hβ1),
    (rpow_le_of_le_exp hx hβ2).trans hl2, ?_,
    (rpow_le_of_le_exp hx (by linarith)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))

/-- Brief 75's `T₂` box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000})`
lies in `T₂` at `(α, β)` for `α ⩽ 1/5` and `β ⩽ 1995/6000`. -/
theorem box_mem_one_gen {α β : ℝ} (hα : α ≤ 1 / 5) (hβ : β ≤ 1995 / 6000) :
    ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box1a x 0, ∀ p₂ ∈ piece box1b x 0,
      ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriplesGen α β 1 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box1a, box1b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box1a, box1b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  have h12 : (p₁ : ℝ) ≤ p₂ := hu1.le.trans ((rpow_le_of_le_exp hx (by norm_num)).trans hl2)
  rw [mem_switchedTriplesGen_one_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx hβ).trans hl1, by exact_mod_cast h12, ?_,
    (rpow_le_of_le_exp hx (by linarith)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))

/-- **The lower bound at `(α, β)`**: `W_j ⩾ c·x/log x` (both `j`), for `α ⩽ 1/5` and
`1/4 ⩽ β ⩽ 1995/6000`; conditional on `siegelWalfisz_obligation`. -/
theorem switchedWGen_ge_gen (hSW : siegelWalfisz_obligation) {α β : ℝ} (hα : α ≤ 1 / 5)
    (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 1995 / 6000) (j : Fin 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ) := by
  fin_cases j
  · exact switchedWGen_ge_of_box hSW α β 0 box0a box0b (by norm_num [box0a])
      (by norm_num [box0a]) (by norm_num [box0b]) (by norm_num [box0b])
      (by norm_num [box0a, box0b]) (box_mem_zero_gen hα hβ1 (by linarith))
  · exact switchedWGen_ge_of_box hSW α β 1 box1a box1b (by norm_num [box1a])
      (by norm_num [box1a]) (by norm_num [box1b]) (by norm_num [box1b])
      (by norm_num [box1a, box1b]) (box_mem_one_gen hα hβ2)

/-- **The switched part at `(α, β)`**, from density bounds `D_j` for the masses `W_j`:
eventually `½T₀ + T₁ ⩽ X₁·V₁(x^α)·2e^γ·(6α·F₀(6θ)·(½D₀ + D₁) + η)`. Conditional on
`linearSieve_obligation` and `siegelWalfisz_obligation`. Not a positive count. -/
theorem switchedSumGen_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α β : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α ≤ β) (hα6 : α ≤ 1 / 6) (hab : 2 / 5 ≤ α + β)
    (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 1995 / 6000) (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      1 / 2 * switchedTGen α β 0 x + switchedTGen α β 1 x ≤
        msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant) *
          (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1) + η) := by
  intro η hη
  have hSD := SwitchedBVGen.switchedDistributionGen_of_siegelWalfisz hSW hα hαβ hab
  have hup : ∀ j : Fin 2, ∀ᶠ x : ℕ in atTop,
      switchedTGen α β j x ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D j) + η) := fun j =>
    switched_upper_normalisedGen hLS hα hαβ hα6 hSD j
      (switchedWGen_ge_gen hSW (by linarith) hβ1 hβ2 j) (D j) (hD j) (hmass j) η hη
  have hE : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  filter_upwards [hup 0, hup 1, eventually_ge_atTop 2] with x h0 h1 hx2
  have hX0 : 0 ≤ msLogWeightSum x := by
    unfold msLogWeightSum
    refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
    have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX0 (V1_pos _).le
  rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
  set XV := msLogWeightSum x * V1 (zChenGen α x)
  set E := Real.exp Real.eulerMascheroniConstant
  set c := 6 * α * ChenMargin.sieveF0 (2994 / 1000)
  have key : XV * (3 / 2 * η) ≤ XV * (2 * E * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hXV
  nlinarith [key]

/-! ### The quantitative positivity, with the budget as a parameter -/

/-- **The quantitative positivity of the dyadic Chen sum at `(α, β)`**, with margin budget
`c`, conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`. Hypotheses: the
side conditions of the sieve and switched theorems, density bounds `D_j` for the masses, and
the margin inequality in doubled units
`c + 2·6α·F₀(6θ)·(½D₀ + D₁) ⩽ 2f₀(θ/α) − ∫_α^β F₀((θ − t)/α)/t dt`.
Conclusion: eventually `vConst·2e^γ·c/4 · x/(log x)² ⩽ Σ_p w(2p + 1)`.

The η budget: `c/4` on the sieve side, `c/8` on the switched side (doubled, `c/4`), so
`2S₁ − S₂ − T₀ − 2T₁ ⩾ c/2` in units of `X₁·V₁(x^α)·2e^γ`. At `c = 1/100` this is
Brief 100's `E/200`. -/
theorem dyadicWeightedGen_ge_quant (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) {α β : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α < β)
    (hα6 : α ≤ 1 / 6) (hab : 2 / 5 ≤ α + β) (hβθ : α + β ≤ 499 / 1000)
    (h6 : 499 / 1000 ≤ 6 * α) (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 1995 / 6000)
    (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c)
    (hm : c + 2 * (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
        (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t)) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 * x /
      Real.log x ^ 2 ≤ dyadicWeightedGen α β x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  have hα0 : 0 < α := by linarith
  filter_upwards [chenMainSmallGen_combined hLS hSW hα0 hαβ hβθ h6 (c / 4) (by positivity),
    switchedSumGen_upper hLS hSW hα hαβ.le hα6 hab hβ1 hβ2 D hD hmass (c / 8) (by positivity),
    eventually_ge_atTop 3] with x h12 hT hx3
  have hx2 : 2 ≤ x := by omega
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 / 2 * x / Real.log x ≤ msLogWeightSum x := msLogWeightSum_ge_half x hx2
  have hV : vConst / Real.log x ≤ V1 (zChenGen α x) :=
    V1_zChenGen_ge hα0 (by linarith) hx2
  have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX0 (V1_pos _).le
  have hXV : vConst * x / (2 * Real.log x ^ 2) ≤ msLogWeightSum x * V1 (zChenGen α x) := by
    calc vConst * x / (2 * Real.log x ^ 2) =
          (1 / 2 * x / Real.log x) * (vConst / Real.log x) := by field_simp
      _ ≤ msLogWeightSum x * V1 (zChenGen α x) :=
          mul_le_mul hX hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hdec := dyadicWeightedGen_ge α β x
  set XV := msLogWeightSum x * V1 (zChenGen α x) with hXVdef
  set B := 6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1) with hBdef
  set M := 2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
      (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t) with hMdef
  have h12' : XV * E * (M - c / 4) ≤ 2 * (S1Gen α x : ℝ) - (S2Gen α β x : ℝ) := h12
  have hT' : 1 / 2 * switchedTGen α β 0 x + switchedTGen α β 1 x ≤ XV * E * (B + c / 8) := hT
  have hXVm : XV * E * (c + 2 * B) ≤ XV * E * M :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
  have hlow : XV * E * (c / 2) ≤ dyadicWeightedGen α β x := by
    nlinarith
  have hfin : vConst * E * c / 4 * x / Real.log x ^ 2 ≤ XV * E * (c / 2) := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E * (c / 2) by positivity)
    calc vConst * E * c / 4 * x / Real.log x ^ 2 =
          vConst * x / (2 * Real.log x ^ 2) * (E * (c / 2)) := by field_simp; ring
      _ ≤ XV * (E * (c / 2)) := h
      _ = XV * E * (c / 2) := by ring
  linarith

/-! ### The count, with the budget as a parameter -/

/-- The constant bookkeeping: `(c/(1/100))·K = (K₁ − K₁/2)/2` with `K₁ = vConst·2e^γ·c/4`. -/
theorem count_const_eq (c X L : ℝ) :
    c / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * X / L ^ 2 =
      (vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 * X / L ^ 2 -
        vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 / 2 * X / L ^ 2) / 2 := by
  ring

open scoped Classical in
/-- **The count at `X^α` with budget `c`, conditional** on `linearSieve_obligation` and
`siegelWalfisz_obligation`, for admissible `(α, β)` with density bounds `D_j` and the margin
inequality: for all large `X`, at least `(c/(1/100))·vConst·2e^γ/1600 · X/(log X)²` primes
`p ∈ (X, 2X]` have `2p + 1` with at most two prime factors (counted with multiplicity), every
one of them at least `X^α`. At `c = 1/100` the constant is Theorem 41's `K`. -/
theorem chenCountGen_lower_of (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α β : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α < β) (hα6 : α ≤ 1 / 6) (hab : 2 / 5 ≤ α + β)
    (hβθ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) (hβ1 : 1 / 4 ≤ β)
    (hβ2 : β ≤ 1995 / 6000) (hnum : 201 / 200 ≤ α + 3 * β)
    (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c)
    (hm : c + 2 * (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
        (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
          (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ α ≤ r).card : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hK1 : 0 < vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 := by
    have := vConst_pos; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((dyadicWeightedGen_ge_quant hLS hSW hα hαβ hα6 hab hβθ h6 hβ1 hβ2 D hD hmass hc hm).and
      ((excGen_bound_small hα0 (half_pos hK1)).and
        ((NS_lt_zGen_mul_yGen_cubeGen hα0 hnum).and (eventually_ge_atTop 2))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hE, hN, hX2⟩ := hX₀ X hX
  have hcnt := dyadicWeightedGen_sub_exc_le hαβ.le hX2 hN
  have hexc : 2 * ((dyadicExcGen α β X).card : ℝ) ≤
      2 * (4 * (X : ℝ) + 1) / ((zGen α X : ℝ) - 1) := by
    have := card_dyadicExcGen_le (β := β) hα0 hX2
    rw [mul_div_assoc]
    linarith
  rw [count_const_eq]
  linarith

/-! ### Consistency with Brief 100 -/

open scoped Classical in
/-- **Consistency**: Brief 100's `chenCount8_lower_of` statement, derived from the general
theorem at `(1/8, 3/10)` with budget `c = 1/100` and Brief 99's inputs
(`switchedDensity8`, `switchedMass8_le`, `chenMarginD8_ge`). The check that the general
assembly is the one Brief 100 proved; `chenCount8_lower_of` itself is unchanged. -/
theorem chenCount8_lower_of_gen (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCountGen_lower_of hLS hSW (α := 1 / 8) (β := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) SwitchedGrid8.switchedDensity8
    (fun j => by unfold SwitchedGrid8.switchedDensity8; split_ifs <;> norm_num)
    (fun j η hη => SwitchedGrid8.switchedMass8_le hSW j hη) (c := 1 / 100) (by norm_num)
    SwitchedGrid8.chenMarginD8_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  ring

end PsiQ2.ChenAssemblyGen
