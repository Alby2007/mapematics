import PsiQ2.SophieGermain.LowerBound.ChenNumericsGen

/-!
# Brief 116: Chen's constant comparison at `(α, β) = (7 / 48, 287 / 1000)`

This file proves `21 / 20000 ⩽ chenMarginGen (7 / 48) (287 / 1000) (1/1000)` (`chenMargin748_ge`), the exact
margin (with the densities `δ₁`, `δ₂`) at sifting exponent `α = 7 / 48`, switching exponent
`β = 287 / 1000` and sieve level `x^{499/1000}`, as Brief 97's `chenMargin8_ge` does at
`(1/8, 3/10)`. The branches (our analysis, checked here in Lean):
* `θ/α = 3.421714`, in `[2, 4]`, so `f₀(θ/α) = log(θ/α − 1)/(θ/α)` (`cm748_sieveSmallF0_ge`);
* on `t ∈ [α, β]` the argument `(θ − t)/α` lies in `[1.4537, 2.4217] ⊆ [1, 3]`, so `F₀ = 1/u` and
  the `S₂` integral has the closed form of `ChenNumericsGen.chenS2_integral_eq`;
* the switched coefficient is `6α·F₀(2.994) = 6α/2.994`;
* `δ₁` and `δ₂` are bounded by upper step sums, 80 and 20 equal steps, with rational upper
  bounds for `log` (`cm748_delta1_le`, `cm748_delta2_le`).

The interval value (`tools/chen_exponent/frontier.py`) is `≈ 0.00124 (lower bound from the step tables)`. **Unconditional**, an
inequality about explicit real functions; by itself it makes no statement about primes. The
count needs the margin with the grid densities instead (the grid file of this instance).
-/

namespace PsiQ2.ChenMargin748

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral
  PsiQ2.ChenNumericsGen

/-! ### The main term -/

theorem cm748_arg : (499 / 1000 : ℝ) / (7 / 48) = 2994 / 875 := by norm_num

/-- `f₀(θ/α) ⩾ 2·0.44223783/(θ/α)`, on the branch `f₀(s) = log(s − 1)/s`. -/
theorem cm748_sieveSmallF0_ge :
    2 * (44223783 / 100000000 : ℝ) / (2994 / 875) ≤ sieveSmallF0 (2994 / 875) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * (44223783 / 100000000 : ℝ) ≤ Real.log (2994 / 875 - 1) := by
    rw [show (2994 / 875 : ℝ) - 1 = 2119 / 875 by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-! ### The `S₂` integral -/

theorem cm748_S2_arg :
    (287 / 1000 : ℝ) * (499 / 1000 - 7 / 48) / (7 / 48 * (499 / 1000 - 287 / 1000)) =
      86879 / 26500 := by norm_num

/-- `log(86879 / 26500) ⩽ 59368581 / 50000000`. -/
theorem cm748_log_S2_le : Real.log (86879 / 26500) ≤ (59368581 / 50000000 : ℝ) :=
  log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])

/-- **The `S₂` integral at `(7 / 48, 287 / 1000)`**, from `chenS2_integral_eq`. -/
theorem cm748_S2_eq :
    ∫ t in (7 / 48 : ℝ)..(287 / 1000), sieveF0 ((499 / 1000 - t) / (7 / 48)) / t =
      Real.log (86879 / 26500) / (2994 / 875) := by
  rw [chenS2_integral_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num), cm748_S2_arg,
    cm748_arg]

/-! ### `δ₁(7 / 48, 287 / 1000)`, 80 steps -/

theorem cm748_d1_tab_0 :
    ∫ a in (7 / 48 : ℝ)..(7 / 48), chenD1G (287 / 1000) a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm748_d1_tab_1 :
    ∫ a in (7 / 48 : ℝ)..(70847 / 480000), chenD1G (287 / 1000) a ≤ (9649369 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 7 / 48) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_0
    (fun a ha => chenD1G_le (lo := 7 / 48) (hi := 70847 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (68117099 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_2 :
    ∫ a in (7 / 48 : ℝ)..(11949 / 80000), chenD1G (287 / 1000) a ≤ (19159409 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 70847 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_1
    (fun a ha => chenD1G_le (lo := 70847 / 480000) (hi := 11949 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (16951373 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_3 :
    ∫ a in (7 / 48 : ℝ)..(72541 / 480000), chenD1G (287 / 1000) a ≤ (14266589 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 11949 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_2
    (fun a ha => chenD1G_le (lo := 11949 / 80000) (hi := 72541 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6749291 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_4 :
    ∫ a in (7 / 48 : ℝ)..(18347 / 120000), chenD1G (287 / 1000) a ≤ (18886813 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 72541 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_3
    (fun a ha => chenD1G_le (lo := 72541 / 480000) (hi := 18347 / 120000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (67179349 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_5 :
    ∫ a in (7 / 48 : ℝ)..(4949 / 32000), chenD1G (287 / 1000) a ≤ (46883597 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 18347 / 120000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_4
    (fun a ha => chenD1G_le (lo := 18347 / 120000) (hi := 4949 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (66864801 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_6 :
    ∫ a in (7 / 48 : ℝ)..(37541 / 240000), chenD1G (287 / 1000) a ≤ (13966459 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4949 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_5
    (fun a ha => chenD1G_le (lo := 4949 / 32000) (hi := 37541 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (3327463 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_7 :
    ∫ a in (7 / 48 : ℝ)..(75929 / 480000), chenD1G (287 / 1000) a ≤ (64722993 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 37541 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_6
    (fun a ha => chenD1G_le (lo := 37541 / 240000) (hi := 75929 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (66232721 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_8 :
    ∫ a in (7 / 48 : ℝ)..(3199 / 20000), chenD1G (287 / 1000) a ≤ (73457627 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 75929 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_7
    (fun a ha => chenD1G_le (lo := 75929 / 480000) (hi := 3199 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (8239397 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_9 :
    ∫ a in (7 / 48 : ℝ)..(77623 / 480000), chenD1G (287 / 1000) a ≤ (8207221 / 100000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3199 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_8
    (fun a ha => chenD1G_le (lo := 3199 / 20000) (hi := 77623 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (3279831 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_10 :
    ∫ a in (7 / 48 : ℝ)..(7847 / 48000), chenD1G (287 / 1000) a ≤ (90569131 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 77623 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_9
    (fun a ha => chenD1G_le (lo := 77623 / 480000) (hi := 7847 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32638523 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_11 :
    ∫ a in (7 / 48 : ℝ)..(26439 / 160000), chenD1G (287 / 1000) a ≤ (98950699 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 7847 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_10
    (fun a ha => chenD1G_le (lo := 7847 / 48000) (hi := 26439 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2029889 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_12 :
    ∫ a in (7 / 48 : ℝ)..(20041 / 120000), chenD1G (287 / 1000) a ≤ (107219147 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 26439 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_11
    (fun a ha => chenD1G_le (lo := 26439 / 160000) (hi := 20041 / 120000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32317409 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_13 :
    ∫ a in (7 / 48 : ℝ)..(81011 / 480000), chenD1G (287 / 1000) a ≤ (23075327 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 20041 / 120000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_12
    (fun a ha => chenD1G_le (lo := 20041 / 120000) (hi := 81011 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1286243 / 2000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_14 :
    ∫ a in (7 / 48 : ℝ)..(13643 / 80000), chenD1G (287 / 1000) a ≤ (30856313 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 81011 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_13
    (fun a ha => chenD1G_le (lo := 81011 / 480000) (hi := 13643 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (31994219 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_15 :
    ∫ a in (7 / 48 : ℝ)..(16541 / 96000), chenD1G (287 / 1000) a ≤ (131367021 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 13643 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_14
    (fun a ha => chenD1G_le (lo := 13643 / 80000) (hi := 16541 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2546547 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_16 :
    ∫ a in (7 / 48 : ℝ)..(2611 / 15000), chenD1G (287 / 1000) a ≤ (1392039 / 10000000 : ℝ) :=
  (ChenMargin.chain_step (b := 16541 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_15
    (fun a ha => chenD1G_le (lo := 16541 / 96000) (hi := 2611 / 15000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (63337853 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_17 :
    ∫ a in (7 / 48 : ℝ)..(28133 / 160000), chenD1G (287 / 1000) a ≤ (73468893 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2611 / 15000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_16
    (fun a ha => chenD1G_le (lo := 2611 / 15000) (hi := 28133 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (63010967 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_18 :
    ∫ a in (7 / 48 : ℝ)..(42623 / 240000), chenD1G (287 / 1000) a ≤ (30914103 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 28133 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_17
    (fun a ha => chenD1G_le (lo := 28133 / 160000) (hi := 42623 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (489711 / 781250 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_19 :
    ∫ a in (7 / 48 : ℝ)..(86093 / 480000), chenD1G (287 / 1000) a ≤ (162103867 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 42623 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_18
    (fun a ha => chenD1G_le (lo := 42623 / 240000) (hi := 86093 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6235397 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_20 :
    ∫ a in (7 / 48 : ℝ)..(1449 / 8000), chenD1G (287 / 1000) a ≤ (84769783 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 86093 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_19
    (fun a ha => chenD1G_le (lo := 86093 / 480000) (hi := 1449 / 8000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (31011923 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_21 :
    ∫ a in (7 / 48 : ℝ)..(87787 / 480000), chenD1G (287 / 1000) a ≤ (88439643 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1449 / 8000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_20
    (fun a ha => chenD1G_le (lo := 1449 / 8000) (hi := 87787 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (61692629 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_22 :
    ∫ a in (7 / 48 : ℝ)..(44317 / 240000), chenD1G (287 / 1000) a ≤ (184124647 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 87787 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_21
    (fun a ha => chenD1G_le (lo := 87787 / 480000) (hi := 44317 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (61360311 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_23 :
    ∫ a in (7 / 48 : ℝ)..(29827 / 160000), chenD1G (287 / 1000) a ≤ (95638611 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 44317 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_22
    (fun a ha => chenD1G_le (lo := 44317 / 240000) (hi := 29827 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (12205377 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_24 :
    ∫ a in (7 / 48 : ℝ)..(11291 / 60000), chenD1G (287 / 1000) a ≤ (198338537 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 29827 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_23
    (fun a ha => chenD1G_le (lo := 29827 / 160000) (hi := 11291 / 60000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (60692343 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_25 :
    ∫ a in (7 / 48 : ℝ)..(3647 / 19200), chenD1G (287 / 1000) a ≤ (25663759 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 11291 / 60000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_24
    (fun a ha => chenD1G_le (lo := 11291 / 60000) (hi := 3647 / 19200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (30178339 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_26 :
    ∫ a in (7 / 48 : ℝ)..(15337 / 80000), chenD1G (287 / 1000) a ≤ (13262079 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 3647 / 19200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_25
    (fun a ha => chenD1G_le (lo := 3647 / 19200) (hi := 15337 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (60019883 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_27 :
    ∫ a in (7 / 48 : ℝ)..(92869 / 480000), chenD1G (287 / 1000) a ≤ (218989507 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 15337 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_26
    (fun a ha => chenD1G_le (lo := 15337 / 80000) (hi := 92869 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1193639 / 2000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_28 :
    ∫ a in (7 / 48 : ℝ)..(23429 / 120000), chenD1G (287 / 1000) a ≤ (56425039 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 92869 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_27
    (fun a ha => chenD1G_le (lo := 92869 / 480000) (hi := 23429 / 120000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (59342871 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_29 :
    ∫ a in (7 / 48 : ℝ)..(31521 / 160000), chenD1G (287 / 1000) a ≤ (9293061 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 23429 / 120000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_28
    (fun a ha => chenD1G_le (lo := 23429 / 120000) (hi := 31521 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (29501319 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_30 :
    ∫ a in (7 / 48 : ℝ)..(9541 / 48000), chenD1G (287 / 1000) a ≤ (59717473 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 31521 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_29
    (fun a ha => chenD1G_le (lo := 31521 / 160000) (hi := 9541 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (14665311 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_31 :
    ∫ a in (7 / 48 : ℝ)..(96257 / 480000), chenD1G (287 / 1000) a ≤ (122665749 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9541 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_30
    (fun a ha => chenD1G_le (lo := 9541 / 48000) (hi := 96257 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1457967 / 2500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_32 :
    ∫ a in (7 / 48 : ℝ)..(2023 / 10000), chenD1G (287 / 1000) a ≤ (251712549 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 96257 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_31
    (fun a ha => chenD1G_le (lo := 96257 / 480000) (hi := 2023 / 10000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (57974939 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_33 :
    ∫ a in (7 / 48 : ℝ)..(97951 / 480000), chenD1G (287 / 1000) a ≤ (32251777 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2023 / 10000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_32
    (fun a ha => chenD1G_le (lo := 2023 / 10000) (hi := 97951 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (14407503 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_34 :
    ∫ a in (7 / 48 : ℝ)..(49399 / 240000), chenD1G (287 / 1000) a ≤ (132118819 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 97951 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_33
    (fun a ha => chenD1G_le (lo := 97951 / 480000) (hi := 49399 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (57283891 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_35 :
    ∫ a in (7 / 48 : ℝ)..(6643 / 32000), chenD1G (287 / 1000) a ≤ (135191961 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 49399 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_34
    (fun a ha => chenD1G_le (lo := 49399 / 240000) (hi := 6643 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (56936569 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_36 :
    ∫ a in (7 / 48 : ℝ)..(25123 / 120000), chenD1G (287 / 1000) a ≤ (55290829 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6643 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_35
    (fun a ha => chenD1G_le (lo := 6643 / 32000) (hi := 25123 / 120000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (11317607 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_37 :
    ∫ a in (7 / 48 : ℝ)..(101339 / 480000), chenD1G (287 / 1000) a ≤ (141224677 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 25123 / 120000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_36
    (fun a ha => chenD1G_le (lo := 25123 / 120000) (hi := 101339 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (56238283 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_38 :
    ∫ a in (7 / 48 : ℝ)..(17031 / 80000), chenD1G (287 / 1000) a ≤ (144185283 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 101339 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_37
    (fun a ha => chenD1G_le (lo := 101339 / 480000) (hi := 17031 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (55887303 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_39 :
    ∫ a in (7 / 48 : ℝ)..(103033 / 480000), chenD1G (287 / 1000) a ≤ (73554693 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 17031 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_38
    (fun a ha => chenD1G_le (lo := 17031 / 80000) (hi := 103033 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (27767543 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_40 :
    ∫ a in (7 / 48 : ℝ)..(2597 / 12000), chenD1G (287 / 1000) a ≤ (37499367 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 103033 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_39
    (fun a ha => chenD1G_le (lo := 103033 / 480000) (hi := 2597 / 12000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (441453 / 800000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_41 :
    ∫ a in (7 / 48 : ℝ)..(34909 / 160000), chenD1G (287 / 1000) a ≤ (152849997 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2597 / 12000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_40
    (fun a ha => chenD1G_le (lo := 2597 / 12000) (hi := 34909 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5482691 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_42 :
    ∫ a in (7 / 48 : ℝ)..(52787 / 240000), chenD1G (287 / 1000) a ≤ (311334859 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 34909 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_41
    (fun a ha => chenD1G_le (lo := 34909 / 160000) (hi := 52787 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13617733 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_43 :
    ∫ a in (7 / 48 : ℝ)..(106421 / 480000), chenD1G (287 / 1000) a ≤ (158450209 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 52787 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_42
    (fun a ha => chenD1G_le (lo := 52787 / 240000) (hi := 106421 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (54113683 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_44 :
    ∫ a in (7 / 48 : ℝ)..(8939 / 40000), chenD1G (287 / 1000) a ≤ (64479507 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 106421 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_43
    (fun a ha => chenD1G_le (lo := 106421 / 480000) (hi := 8939 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (53755153 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_45 :
    ∫ a in (7 / 48 : ℝ)..(21623 / 96000), chenD1G (287 / 1000) a ≤ (327827051 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8939 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_44
    (fun a ha => chenD1G_le (lo := 8939 / 40000) (hi := 21623 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13348833 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_46 :
    ∫ a in (7 / 48 : ℝ)..(54481 / 240000), chenD1G (287 / 1000) a ≤ (41648723 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 21623 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_45
    (fun a ha => chenD1G_le (lo := 21623 / 96000) (hi := 54481 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (53034213 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_47 :
    ∫ a in (7 / 48 : ℝ)..(36603 / 160000), chenD1G (287 / 1000) a ≤ (338486531 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 54481 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_46
    (fun a ha => chenD1G_le (lo := 54481 / 240000) (hi := 36603 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6583973 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_48 :
    ∫ a in (7 / 48 : ℝ)..(1729 / 7500), chenD1G (287 / 1000) a ≤ (85929517 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 36603 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_47
    (fun a ha => chenD1G_le (lo := 36603 / 160000) (hi := 1729 / 7500) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (52308037 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_49 :
    ∫ a in (7 / 48 : ℝ)..(111503 / 480000), chenD1G (287 / 1000) a ≤ (6977703 / 20000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1729 / 7500) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_48
    (fun a ha => chenD1G_le (lo := 1729 / 7500) (hi := 111503 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (25971481 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_50 :
    ∫ a in (7 / 48 : ℝ)..(749 / 3200), chenD1G (287 / 1000) a ≤ (353988513 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 111503 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_49
    (fun a ha => chenD1G_le (lo := 111503 / 480000) (hi := 749 / 3200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1031531 / 2000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_51 :
    ∫ a in (7 / 48 : ℝ)..(113197 / 480000), chenD1G (287 / 1000) a ≤ (359028873 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 749 / 3200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_50
    (fun a ha => chenD1G_le (lo := 749 / 3200) (hi := 113197 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5120879 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_52 :
    ∫ a in (7 / 48 : ℝ)..(28511 / 120000), chenD1G (287 / 1000) a ≤ (364006927 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 113197 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_51
    (fun a ha => chenD1G_le (lo := 113197 / 480000) (hi := 28511 / 120000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6354959 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_53 :
    ∫ a in (7 / 48 : ℝ)..(38297 / 160000), chenD1G (287 / 1000) a ≤ (73784671 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 28511 / 120000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_52
    (fun a ha => chenD1G_le (lo := 28511 / 120000) (hi := 38297 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (50469187 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_54 :
    ∫ a in (7 / 48 : ℝ)..(57869 / 240000), chenD1G (287 / 1000) a ≤ (186889409 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 38297 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_53
    (fun a ha => chenD1G_le (lo := 38297 / 160000) (hi := 57869 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2003893 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_55 :
    ∫ a in (7 / 48 : ℝ)..(23317 / 96000), chenD1G (287 / 1000) a ≤ (378573961 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 57869 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_54
    (fun a ha => chenD1G_le (lo := 57869 / 240000) (hi := 23317 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (24862037 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_56 :
    ∫ a in (7 / 48 : ℝ)..(4893 / 20000), chenD1G (287 / 1000) a ≤ (383309411 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 23317 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_55
    (fun a ha => chenD1G_le (lo := 23317 / 96000) (hi := 4893 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1973977 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_57 :
    ∫ a in (7 / 48 : ℝ)..(118279 / 480000), chenD1G (287 / 1000) a ≤ (19399289 / 50000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4893 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_56
    (fun a ha => chenD1G_le (lo := 4893 / 20000) (hi := 118279 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (48973367 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_58 :
    ∫ a in (7 / 48 : ℝ)..(59563 / 240000), chenD1G (287 / 1000) a ≤ (196301831 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 118279 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_57
    (fun a ha => chenD1G_le (lo := 118279 / 480000) (hi := 59563 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (48595889 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_59 :
    ∫ a in (7 / 48 : ℝ)..(39991 / 160000), chenD1G (287 / 1000) a ≤ (198581819 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 59563 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_58
    (fun a ha => chenD1G_le (lo := 59563 / 240000) (hi := 39991 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (24108491 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_60 :
    ∫ a in (7 / 48 : ℝ)..(6041 / 24000), chenD1G (287 / 1000) a ≤ (401666273 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 39991 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_59
    (fun a ha => chenD1G_le (lo := 39991 / 160000) (hi := 6041 / 24000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (47836633 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_61 :
    ∫ a in (7 / 48 : ℝ)..(121667 / 480000), chenD1G (287 / 1000) a ≤ (101528029 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6041 / 24000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_60
    (fun a ha => chenD1G_le (lo := 6041 / 24000) (hi := 121667 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (47454831 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_62 :
    ∫ a in (7 / 48 : ℝ)..(20419 / 80000), chenD1G (287 / 1000) a ≤ (51312713 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 121667 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_61
    (fun a ha => chenD1G_le (lo := 121667 / 480000) (hi := 20419 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (47071567 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_63 :
    ∫ a in (7 / 48 : ℝ)..(123361 / 480000), chenD1G (287 / 1000) a ≤ (207417779 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 20419 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_62
    (fun a ha => chenD1G_le (lo := 20419 / 80000) (hi := 123361 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (11671707 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_64 :
    ∫ a in (7 / 48 : ℝ)..(7763 / 30000), chenD1G (287 / 1000) a ≤ (419114187 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 123361 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_63
    (fun a ha => chenD1G_le (lo := 123361 / 480000) (hi := 7763 / 30000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (46300603 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_65 :
    ∫ a in (7 / 48 : ℝ)..(8337 / 32000), chenD1G (287 / 1000) a ≤ (211669043 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 7763 / 30000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_64
    (fun a ha => chenD1G_le (lo := 7763 / 30000) (hi := 8337 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (45912881 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_66 :
    ∫ a in (7 / 48 : ℝ)..(62951 / 240000), chenD1G (287 / 1000) a ≤ (53438467 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8337 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_65
    (fun a ha => chenD1G_le (lo := 8337 / 32000) (hi := 62951 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (45523649 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_67 :
    ∫ a in (7 / 48 : ℝ)..(126749 / 480000), chenD1G (287 / 1000) a ≤ (431623607 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 62951 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_66
    (fun a ha => chenD1G_le (lo := 62951 / 240000) (hi := 126749 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1410403 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_68 :
    ∫ a in (7 / 48 : ℝ)..(10633 / 40000), chenD1G (287 / 1000) a ≤ (435686157 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 126749 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_67
    (fun a ha => chenD1G_le (lo := 126749 / 480000) (hi := 10633 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (44740611 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_69 :
    ∫ a in (7 / 48 : ℝ)..(128443 / 480000), chenD1G (287 / 1000) a ≤ (43969583 / 100000000 : ℝ) :=
  (ChenMargin.chain_step (b := 10633 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_68
    (fun a ha => chenD1G_le (lo := 10633 / 40000) (hi := 128443 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (44346781 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_70 :
    ∫ a in (7 / 48 : ℝ)..(12929 / 48000), chenD1G (287 / 1000) a ≤ (443653059 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 128443 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_69
    (fun a ha => chenD1G_le (lo := 128443 / 480000) (hi := 12929 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (43951393 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_71 :
    ∫ a in (7 / 48 : ℝ)..(43379 / 160000), chenD1G (287 / 1000) a ≤ (223779133 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 12929 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_70
    (fun a ha => chenD1G_le (lo := 12929 / 48000) (hi := 43379 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10888609 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_72 :
    ∫ a in (7 / 48 : ℝ)..(16373 / 60000), chenD1G (287 / 1000) a ≤ (451411861 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 43379 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_71
    (fun a ha => chenD1G_le (lo := 43379 / 160000) (hi := 16373 / 60000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (43155897 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_73 :
    ∫ a in (7 / 48 : ℝ)..(131831 / 480000), chenD1G (287 / 1000) a ≤ (455214243 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 16373 / 60000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_72
    (fun a ha => chenD1G_le (lo := 16373 / 60000) (hi := 131831 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (42755763 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_74 :
    ∫ a in (7 / 48 : ℝ)..(22113 / 80000), chenD1G (287 / 1000) a ≤ (458965801 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 131831 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_73
    (fun a ha => chenD1G_le (lo := 131831 / 480000) (hi := 22113 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (21177011 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_75 :
    ∫ a in (7 / 48 : ℝ)..(5341 / 19200), chenD1G (287 / 1000) a ≤ (231333457 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 22113 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_74
    (fun a ha => chenD1G_le (lo := 22113 / 80000) (hi := 5341 / 19200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2097533 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_76 :
    ∫ a in (7 / 48 : ℝ)..(33593 / 120000), chenD1G (287 / 1000) a ≤ (116579487 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5341 / 19200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_75
    (fun a ha => chenD1G_le (lo := 5341 / 19200) (hi := 33593 / 120000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (8309133 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_77 :
    ∫ a in (7 / 48 : ℝ)..(45073 / 160000), chenD1G (287 / 1000) a ≤ (234959631 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 33593 / 120000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_76
    (fun a ha => chenD1G_le (lo := 33593 / 120000) (hi := 45073 / 160000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (41139023 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_78 :
    ∫ a in (7 / 48 : ℝ)..(68033 / 240000), chenD1G (287 / 1000) a ≤ (473471203 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 45073 / 160000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_77
    (fun a ha => chenD1G_le (lo := 45073 / 160000) (hi := 68033 / 240000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (254567 / 625000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_79 :
    ∫ a in (7 / 48 : ℝ)..(136913 / 480000), chenD1G (287 / 1000) a ≤ (476974109 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 68033 / 240000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_78
    (fun a ha => chenD1G_le (lo := 68033 / 240000) (hi := 136913 / 480000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5040093 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d1_tab_80 :
    ∫ a in (7 / 48 : ℝ)..(287 / 1000), chenD1G (287 / 1000) a ≤ (480428309 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 136913 / 480000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 7 / 48) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm748_d1_tab_79
    (fun a ha => chenD1G_le (lo := 136913 / 480000) (hi := 287 / 1000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (39909079 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₁(7 / 48, 287 / 1000)`**, from 80 steps: at most `0.480428309`. -/
theorem cm748_delta1_le : chenDelta1Gen (7 / 48) (287 / 1000) ≤ (480428309 / 1000000000 : ℝ) := by
  rw [chenDelta1Gen_eq_D1G (by norm_num) (by norm_num) (by norm_num)]
  exact cm748_d1_tab_80

/-! ### `δ₂(287 / 1000)`, 20 steps -/

theorem cm748_d2_tab_0 :
    ∫ a in (287 / 1000 : ℝ)..(287 / 1000), ChenMargin8.chen8D2 a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm748_d2_tab_1 :
    ∫ a in (287 / 1000 : ℝ)..(17359 / 60000), ChenMargin8.chen8D2 a ≤ (2235693 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 287 / 1000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_0
    (fun a ha => chenD2G_le (lo := 287 / 1000) (hi := 17359 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (19747857 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_2 :
    ∫ a in (287 / 1000 : ℝ)..(8749 / 30000), ChenMargin8.chen8D2 a ≤ (4353813 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 17359 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_1
    (fun a ha => chenD2G_le (lo := 17359 / 60000) (hi := 8749 / 30000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (18799079 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_3 :
    ∫ a in (287 / 1000 : ℝ)..(5879 / 20000), ChenMargin8.chen8D2 a ≤ (6355263 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8749 / 30000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_2
    (fun a ha => chenD2G_le (lo := 8749 / 30000) (hi := 5879 / 20000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (35694923 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_4 :
    ∫ a in (287 / 1000 : ℝ)..(1111 / 3750), ChenMargin8.chen8D2 a ≤ (16481789 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5879 / 20000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_3
    (fun a ha => chenD2G_le (lo := 5879 / 20000) (hi := 1111 / 3750) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (8446409 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_5 :
    ∫ a in (287 / 1000 : ℝ)..(3583 / 12000), ChenMargin8.chen8D2 a ≤ (4004603 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1111 / 3750) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_4
    (fun a ha => chenD2G_le (lo := 1111 / 3750) (hi := 3583 / 12000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (31869919 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_6 :
    ∫ a in (287 / 1000 : ℝ)..(3009 / 10000), ChenMargin8.chen8D2 a ≤ (11667853 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3583 / 12000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_5
    (fun a ha => chenD2G_le (lo := 3583 / 12000) (hi := 3009 / 10000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (5989477 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_7 :
    ∫ a in (287 / 1000 : ℝ)..(18193 / 60000), ChenMargin8.chen8D2 a ≤ (1651329 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 3009 / 10000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_6
    (fun a ha => chenD2G_le (lo := 3009 / 10000) (hi := 18193 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (28017641 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_8 :
    ∫ a in (287 / 1000 : ℝ)..(4583 / 15000), ChenMargin8.chen8D2 a ≤ (5856199 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 18193 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_7
    (fun a ha => chenD2G_le (lo := 18193 / 60000) (hi := 4583 / 15000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (13040143 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_9 :
    ∫ a in (287 / 1000 : ℝ)..(6157 / 20000), ChenMargin8.chen8D2 a ≤ (7979027 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4583 / 15000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_8
    (fun a ha => chenD2G_le (lo := 4583 / 15000) (hi := 6157 / 20000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (24134907 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_10 :
    ∫ a in (287 / 1000 : ℝ)..(1861 / 6000), ChenMargin8.chen8D2 a ≤ (17163859 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6157 / 20000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_9
    (fun a ha => chenD2G_le (lo := 6157 / 20000) (hi := 1861 / 6000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (4436217 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_11 :
    ∫ a in (287 / 1000 : ℝ)..(18749 / 60000), ChenMargin8.chen8D2 a ≤ (7303369 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1861 / 6000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_10
    (fun a ha => chenD2G_le (lo := 1861 / 6000) (hi := 18749 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (20218389 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_12 :
    ∫ a in (287 / 1000 : ℝ)..(787 / 2500), ChenMargin8.chen8D2 a ≤ (7696883 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 18749 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_11
    (fun a ha => chenD2G_le (lo := 18749 / 60000) (hi := 787 / 2500) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (9123189 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_13 :
    ∫ a in (287 / 1000 : ℝ)..(19027 / 60000), ChenMargin8.chen8D2 a ≤ (20115631 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 787 / 2500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_12
    (fun a ha => chenD2G_le (lo := 787 / 2500) (hi := 19027 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (16264599 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_14 :
    ∫ a in (287 / 1000 : ℝ)..(9583 / 30000), ChenMargin8.chen8D2 a ≤ (2609883 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 19027 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_13
    (fun a ha => chenD2G_le (lo := 19027 / 60000) (hi := 9583 / 30000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (14272587 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_15 :
    ∫ a in (287 / 1000 : ℝ)..(1287 / 4000), ChenMargin8.chen8D2 a ≤ (43065661 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9583 / 30000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_14
    (fun a ha => chenD2G_le (lo := 9583 / 30000) (hi := 1287 / 4000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (2453973 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_16 :
    ∫ a in (287 / 1000 : ℝ)..(4861 / 15000), ChenMargin8.chen8D2 a ≤ (22077209 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1287 / 4000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_15
    (fun a ha => chenD2G_le (lo := 1287 / 4000) (hi := 4861 / 15000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (512797 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_17 :
    ∫ a in (287 / 1000 : ℝ)..(19583 / 60000), ChenMargin8.chen8D2 a ≤ (1407027 / 31250000 : ℝ) :=
  (ChenMargin.chain_step (b := 4861 / 15000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_16
    (fun a ha => chenD2G_le (lo := 4861 / 15000) (hi := 19583 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (8230307 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_18 :
    ∫ a in (287 / 1000 : ℝ)..(3287 / 10000), ChenMargin8.chen8D2 a ≤ (45677371 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 19583 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_17
    (fun a ha => chenD2G_le (lo := 19583 / 60000) (hi := 3287 / 10000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (6192443 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_19 :
    ∫ a in (287 / 1000 : ℝ)..(19861 / 60000), ChenMargin8.chen8D2 a ≤ (46112219 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3287 / 10000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_18
    (fun a ha => chenD2G_le (lo := 3287 / 10000) (hi := 19861 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (4141811 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm748_d2_tab_20 :
    ∫ a in (287 / 1000 : ℝ)..(1 / 3), ChenMargin8.chen8D2 a ≤ (46329597 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 19861 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm748_d2_tab_19
    (fun a ha => chenD2G_le (lo := 19861 / 60000) (hi := 1 / 3) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (415571 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₂(287 / 1000)`**, from 20 steps: at most `0.046329597`. -/
theorem cm748_delta2_le : chenDelta2Gen (287 / 1000) ≤ (46329597 / 1000000000 : ℝ) := by
  rw [chenDelta2Gen_eq_D2 (by norm_num) (by norm_num)]
  exact cm748_d2_tab_20

/-! ### The comparison -/

/-- **Chen's constant comparison at `(7 / 48, 287 / 1000)`**:
`21 / 20000 ⩽ M(7 / 48, 287 / 1000, 1/1000)`. Unconditional; the interval value is `≈ 0.00124 (lower bound from the step tables)`.
A margin, not the endpoint. -/
theorem chenMargin748_ge : (21 / 20000 : ℝ) ≤ chenMarginGen (7 / 48) (287 / 1000) (1 / 1000) := by
  unfold chenMarginGen
  simp only [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num]
  rw [cm748_S2_eq, cm748_arg]
  have hF : sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact sieveF0_of_le (by norm_num)
  rw [hF]
  have h1 := cm748_sieveSmallF0_ge
  have h2 := cm748_log_S2_le
  have h3 := cm748_delta1_le
  have h4 := cm748_delta2_le
  have h2' : Real.log (86879 / 26500) / (2994 / 875) ≤ (59368581 / 50000000 : ℝ) / (2994 / 875) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.ChenMargin748
