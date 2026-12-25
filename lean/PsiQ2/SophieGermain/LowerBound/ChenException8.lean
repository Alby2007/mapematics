import PsiQ2.SophieGermain.LowerBound.ChenDyadic8

/-!
# The exceptional set at sifting level `x^{1/8}` (Brief 100, WS2)

Chen's weight certifies `Ω(2p + 1) ⩽ 2` only when no prime `q ∈ [z, y)` has `q² | 2p + 1`
(`chenWeight2_pos_isAlmostPrime`). The support elements where this fails are the
exceptions, `dyadicExc8 x`. This file bounds them, with no sieve input:
* `card_dyadicExc8_le`: `#dyadicExc8 x ⩽ (4x + 1)/(z − 1)` for `x ⩾ 2`, through the injection
  `p ↦ 2p + 1` into Brief 48's `chenExceptions (2x)` and its bound `chenExceptions_card_le`;
* `exc8_small`: for every `K > 0`, eventually `#dyadicExc8 x ⩽ K·x/(log x)²`, since
  `x/x^{1/8} = x^{7/8}` is far below `x/(log x)²`.

The estimate uses only `z = ⌈x^{1/8}⌉` (and `z ⩽ y`); it feeds the counting step of
`ChenCount8.lean`, where the weight on the exceptions (at most `2` each) is subtracted from
the weighted sum. Unconditional.
-/

namespace PsiQ2.ChenException8

open Finset Filter Real PsiQ2.MertensPowerRange PsiQ2.SwitchedDistribution PsiQ2.ChenMainTerms
  PsiQ2.ChenPositiveCount PsiQ2.ChenParamsGen PsiQ2.ChenDyadic8

/-- **The exceptions at `(1/8, 3/10)`**: the support primes `p` with `q² | 2p + 1` for some
prime `q ∈ [⌈x^{1/8}⌉, ⌈x^{3/10}⌉)`. -/
noncomputable def dyadicExc8 (x : ℕ) : Finset ℕ :=
  (dyadicSupport8 x).filter fun p =>
    ∃ q ∈ Ico (zGen (1 / 8) x) (yGen (3 / 10) x), q.Prime ∧ q ^ 2 ∣ 2 * p + 1

/-- No prime below `⌈x^{1/8}⌉` divides `2p + 1` for `p` in the support. -/
theorem zGen8_le_of_dvd_support {x p r : ℕ} (hp : p ∈ dyadicSupport8 x) (hr : r.Prime)
    (hrd : r ∣ 2 * p + 1) : zGen (1 / 8) x ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrz : (r : ℝ) < zChenGen (1 / 8) x := by
    unfold zChenGen
    exact Nat.lt_ceil.mp hlt
  exact (mem_dyadicSupport8.mp hp).2 r (mem_P1Gen.mpr ⟨hr, hr2, hrz⟩) hrd

/-- A prime factor of `2p + 1`, `p` in the support, is at least `x^{1/8}`. -/
theorem rpow8_le_of_dvd_support {x p r : ℕ} (hp : p ∈ dyadicSupport8 x) (hr : r.Prime)
    (hrd : r ∣ 2 * p + 1) : (x : ℝ) ^ ((1 : ℝ) / 8) ≤ r := by
  have hz : (x : ℝ) ^ ((1 : ℝ) / 8) ≤ zGen (1 / 8) x := Nat.le_ceil _
  have hzr : (zGen (1 / 8) x : ℝ) ≤ r := by exact_mod_cast zGen8_le_of_dvd_support hp hr hrd
  linarith

theorem coprime_sieveProduct8 {x p : ℕ} (hp : p ∈ dyadicSupport8 x) :
    (2 * p + 1).Coprime (sieveProduct (zGen (1 / 8) x)) := by
  refine Nat.coprime_of_dvd fun r hr hrm hrP => ?_
  have hlt : r < zGen (1 / 8) x := by
    unfold sieveProduct at hrP
    obtain ⟨s, hs, hrs⟩ := hr.prime.exists_mem_finset_dvd hrP
    simp only [mem_filter, mem_range] at hs
    have hrs' : r ∣ s := hrs
    rw [(Nat.prime_dvd_prime_iff_eq hr hs.2).mp hrs']
    exact hs.1
  exact absurd (zGen8_le_of_dvd_support hp hr hrm) (not_le.mpr hlt)

theorem two_le_zGen8 {x : ℕ} (hx : 2 ≤ x) : 2 ≤ zGen (1 / 8) x := by
  have hxr : (1 : ℝ) < x := by exact_mod_cast hx
  have h1 : (1 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 8) := Real.one_lt_rpow hxr (by norm_num)
  have : 1 < zGen (1 / 8) x := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

/-- **The exceptional-set bound at `x^{1/8}`**: for `x ⩾ 2`,
`#dyadicExc8 x ⩽ (4x + 1)/(⌈x^{1/8}⌉ − 1)`. By the injection `p ↦ 2p + 1` into Brief 48's
`chenExceptions (2x)` and `chenExceptions_card_le`. Unconditional; no sieve input. -/
theorem card_dyadicExc8_le {x : ℕ} (hx : 2 ≤ x) :
    ((dyadicExc8 x).card : ℝ) ≤ (4 * x + 1) / ((zGen (1 / 8) x : ℝ) - 1) := by
  have hinj : Set.InjOn (fun p : ℕ => 2 * p + 1) (dyadicExc8 x) := fun a _ b _ h => by
    simp only at h; omega
  have hsub : (dyadicExc8 x).image (fun p => 2 * p + 1) ⊆
      chenExceptions (2 * x) (zGen (1 / 8) x) (yGen (3 / 10) x) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hps, hq⟩ := mem_filter.mp hp
    have hps' := mem_dyadicSupport8.mp hps
    rw [mem_chenExceptions, mem_filter]
    refine ⟨⟨?_, coprime_sieveProduct8 hps⟩, hq⟩
    unfold sgChenValues
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hps'.1.2.2⟩, rfl⟩
  have hc : (dyadicExc8 x).card ≤
      (chenExceptions (2 * x) (zGen (1 / 8) x) (yGen (3 / 10) x)).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hb := chenExceptions_card_le (2 * x) (zGen (1 / 8) x) (yGen (3 / 10) x) (two_le_zGen8 hx)
  calc ((dyadicExc8 x).card : ℝ)
      ≤ (chenExceptions (2 * x) (zGen (1 / 8) x) (yGen (3 / 10) x)).card := by exact_mod_cast hc
    _ ≤ (2 * ((2 * x : ℕ) : ℝ) + 1) / ((zGen (1 / 8) x : ℝ) - 1) := hb
    _ = (4 * x + 1) / ((zGen (1 / 8) x : ℝ) - 1) := by push_cast; ring

/-- The bound of `card_dyadicExc8_le`, doubled, is negligible: for `K > 0`, eventually
`2(4x + 1)/(⌈x^{1/8}⌉ − 1) < K·x/(log x)²`. The proof of the frozen `exc_small` with
`w = x^{1/16}`, so that `x^{1/8} = w²`. -/
theorem exc8_bound_small {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop,
      2 * (4 * (x : ℝ) + 1) / ((zGen (1 / 8) x : ℝ) - 1) < K * x / Real.log x ^ 2 := by
  set c := min 1 (K / 40) with hcdef
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcK : c ≤ K / 40 := min_le_right _ _
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 16)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_le_mul_rpow hc (show (0 : ℝ) < 1 / 16 by norm_num),
    hpow.eventually_ge_atTop 2, eventually_ge_atTop 3] with x hlog hw hx3
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  set w := (x : ℝ) ^ ((1 : ℝ) / 16) with hwdef
  have hw0 : 0 < w := by linarith
  have hw2 : (x : ℝ) ^ ((1 : ℝ) / 8) = w ^ 2 := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hz : w ^ 2 ≤ (zGen (1 / 8) x : ℝ) := hw2 ▸ Nat.le_ceil _
  have hzw : w ^ 2 / 2 ≤ (zGen (1 / 8) x : ℝ) - 1 := by nlinarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : Real.log x ^ 2 ≤ c ^ 2 * w ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hlog 2
  have hB : 0 < (zGen (1 / 8) x : ℝ) - 1 := lt_of_lt_of_le (by positivity) hzw
  rw [div_lt_div_iff₀ hB (by positivity)]
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have h1 : 2 * (4 * (x : ℝ) + 1) * Real.log x ^ 2 ≤ 10 * x * (c ^ 2 * w ^ 2) := by
    have : 2 * (4 * (x : ℝ) + 1) ≤ 10 * x := by linarith
    calc 2 * (4 * (x : ℝ) + 1) * Real.log x ^ 2 ≤ 10 * x * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 10 * x * (c ^ 2 * w ^ 2) := mul_le_mul_of_nonneg_left hL (by positivity)
  have h2 : 20 * x * (c ^ 2 * w ^ 2) ≤ K * x * ((zGen (1 / 8) x : ℝ) - 1) := by
    have hK40 : 40 * c ^ 2 ≤ K := by linarith
    calc 20 * x * (c ^ 2 * w ^ 2) = (40 * c ^ 2) * x * (w ^ 2 / 2) := by ring
      _ ≤ K * x * ((zGen (1 / 8) x : ℝ) - 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hK40 (by positivity)) hzw
            (by positivity) (by positivity)
  have h3 : 0 < 10 * (x : ℝ) * (c ^ 2 * w ^ 2) := by positivity
  linarith

/-- **The exceptions are negligible at `x^{1/8}`**: for every `K > 0`, eventually
`#dyadicExc8 x ⩽ K·x/(log x)²`. From `card_dyadicExc8_le` (about `4x/x^{1/8} = 4x^{7/8}`)
and `exc8_bound_small`. Unconditional. -/
theorem exc8_small {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ((dyadicExc8 x).card : ℝ) ≤ K * x / Real.log x ^ 2 := by
  filter_upwards [exc8_bound_small hK, eventually_ge_atTop 2] with x h hx2
  have hb := card_dyadicExc8_le hx2
  have hz : (2 : ℝ) ≤ zGen (1 / 8) x := by exact_mod_cast two_le_zGen8 hx2
  have hpos : 0 ≤ (4 * (x : ℝ) + 1) / ((zGen (1 / 8) x : ℝ) - 1) :=
    div_nonneg (by positivity) (by linarith)
  have h2 : 2 * (4 * (x : ℝ) + 1) / ((zGen (1 / 8) x : ℝ) - 1) =
      2 * ((4 * (x : ℝ) + 1) / ((zGen (1 / 8) x : ℝ) - 1)) := by ring
  linarith

end PsiQ2.ChenException8
