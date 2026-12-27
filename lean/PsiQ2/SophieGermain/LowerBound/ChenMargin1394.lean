import PsiQ2.SophieGermain.LowerBound.ChenNumericsGen

/-!
# Brief 116: Chen's constant comparison at `(α, β) = (13 / 94, 289 / 1000)`

This file proves `1 / 200 ⩽ chenMarginGen (13 / 94) (289 / 1000) (1/1000)` (`chenMargin1394_ge`), the exact
margin (with the densities `δ₁`, `δ₂`) at sifting exponent `α = 13 / 94`, switching exponent
`β = 289 / 1000` and sieve level `x^{499/1000}`, as Brief 97's `chenMargin8_ge` does at
`(1/8, 3/10)`. The branches (our analysis, checked here in Lean):
* `θ/α = 3.608154`, in `[2, 4]`, so `f₀(θ/α) = log(θ/α − 1)/(θ/α)` (`cm1394_sieveSmallF0_ge`);
* on `t ∈ [α, β]` the argument `(θ − t)/α` lies in `[1.5185, 2.6082] ⊆ [1, 3]`, so `F₀ = 1/u` and
  the `S₂` integral has the closed form of `ChenNumericsGen.chenS2_integral_eq`;
* the switched coefficient is `6α·F₀(2.994) = 6α/2.994`;
* `δ₁` and `δ₂` are bounded by upper step sums, 80 and 20 equal steps, with rational upper
  bounds for `log` (`cm1394_delta1_le`, `cm1394_delta2_le`).

The interval value (`tools/chen_exponent/frontier.py`) is `≈ 0.00518 (lower bound from the step tables)`. **Unconditional**, an
inequality about explicit real functions; by itself it makes no statement about primes. The
count needs the margin with the grid densities instead (the grid file of this instance).
-/

namespace PsiQ2.ChenMargin1394

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral
  PsiQ2.ChenNumericsGen

/-! ### The main term -/

theorem cm1394_arg : (499 / 1000 : ℝ) / (13 / 94) = 23453 / 6500 := by norm_num

/-- `f₀(θ/α) ⩾ 2·0.47932131/(θ/α)`, on the branch `f₀(s) = log(s − 1)/s`. -/
theorem cm1394_sieveSmallF0_ge :
    2 * (47932131 / 100000000 : ℝ) / (23453 / 6500) ≤ sieveSmallF0 (23453 / 6500) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * (47932131 / 100000000 : ℝ) ≤ Real.log (23453 / 6500 - 1) := by
    rw [show (23453 / 6500 : ℝ) - 1 = 16953 / 6500 by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-! ### The `S₂` integral -/

theorem cm1394_S2_arg :
    (289 / 1000 : ℝ) * (499 / 1000 - 13 / 94) / (13 / 94 * (499 / 1000 - 289 / 1000)) =
      1633139 / 455000 := by norm_num

/-- `log(1633139 / 455000) ⩽ 127796179 / 100000000`. -/
theorem cm1394_log_S2_le : Real.log (1633139 / 455000) ≤ (127796179 / 100000000 : ℝ) :=
  log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])

/-- **The `S₂` integral at `(13 / 94, 289 / 1000)`**, from `chenS2_integral_eq`. -/
theorem cm1394_S2_eq :
    ∫ t in (13 / 94 : ℝ)..(289 / 1000), sieveF0 ((499 / 1000 - t) / (13 / 94)) / t =
      Real.log (1633139 / 455000) / (23453 / 6500) := by
  rw [chenS2_integral_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num), cm1394_S2_arg,
    cm1394_arg]

/-! ### `δ₁(13 / 94, 289 / 1000)`, 80 steps -/

theorem cm1394_d1_tab_0 :
    ∫ a in (13 / 94 : ℝ)..(13 / 94), chenD1G (289 / 1000) a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm1394_d1_tab_1 :
    ∫ a in (13 / 94 : ℝ)..(527083 / 3760000), chenD1G (289 / 1000) a ≤ (5405603 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 13 / 94) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_0
    (fun a ha => chenD1G_le (lo := 13 / 94) (hi := 527083 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13678781 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_2 :
    ∫ a in (13 / 94 : ℝ)..(267083 / 1880000), chenD1G (289 / 1000) a ≤ (4289801 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 527083 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_1
    (fun a ha => chenD1G_le (lo := 527083 / 3760000) (hi := 267083 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13612887 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_3 :
    ∫ a in (13 / 94 : ℝ)..(541249 / 3760000), chenD1G (289 / 1000) a ≤ (15958853 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 267083 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_2
    (fun a ha => chenD1G_le (lo := 267083 / 1880000) (hi := 541249 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (16933469 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_4 :
    ∫ a in (13 / 94 : ℝ)..(137083 / 940000), chenD1G (289 / 1000) a ≤ (10555361 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 541249 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_3
    (fun a ha => chenD1G_le (lo := 541249 / 3760000) (hi := 137083 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (67402221 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_5 :
    ∫ a in (13 / 94 : ℝ)..(111083 / 752000), chenD1G (289 / 1000) a ≤ (52364193 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 137083 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_4
    (fun a ha => chenD1G_le (lo := 137083 / 940000) (hi := 111083 / 752000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (33534731 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_6 :
    ∫ a in (13 / 94 : ℝ)..(281249 / 1880000), chenD1G (289 / 1000) a ≤ (62349771 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 111083 / 752000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_5
    (fun a ha => chenD1G_le (lo := 111083 / 752000) (hi := 281249 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (8341949 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_7 :
    ∫ a in (13 / 94 : ℝ)..(569581 / 3760000), chenD1G (289 / 1000) a ≤ (72181849 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 281249 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_6
    (fun a ha => chenD1G_le (lo := 281249 / 1880000) (hi := 569581 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (66400603 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_8 :
    ∫ a in (13 / 94 : ℝ)..(72083 / 470000), chenD1G (289 / 1000) a ≤ (40931979 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 569581 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_7
    (fun a ha => chenD1G_le (lo := 569581 / 3760000) (hi := 72083 / 470000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (66064489 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_9 :
    ∫ a in (13 / 94 : ℝ)..(583747 / 3760000), chenD1G (289 / 1000) a ≤ (11424937 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 72083 / 470000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_8
    (fun a ha => chenD1G_le (lo := 72083 / 470000) (hi := 583747 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (65727241 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_10 :
    ∫ a in (13 / 94 : ℝ)..(59083 / 376000), chenD1G (289 / 1000) a ≤ (50395867 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 583747 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_9
    (fun a ha => chenD1G_le (lo := 583747 / 3760000) (hi := 59083 / 376000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (16347213 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_11 :
    ∫ a in (13 / 94 : ℝ)..(597913 / 3760000), chenD1G (289 / 1000) a ≤ (55021911 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 59083 / 376000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_10
    (fun a ha => chenD1G_le (lo := 59083 / 376000) (hi := 597913 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32524657 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_12 :
    ∫ a in (13 / 94 : ℝ)..(151249 / 940000), chenD1G (289 / 1000) a ≤ (29789699 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 597913 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_11
    (fun a ha => chenD1G_le (lo := 597913 / 3760000) (hi := 151249 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (64708619 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_13 :
    ∫ a in (13 / 94 : ℝ)..(612079 / 3760000), chenD1G (289 / 1000) a ≤ (64069791 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 151249 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_12
    (fun a ha => chenD1G_le (lo := 151249 / 940000) (hi := 612079 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1609169 / 2500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_14 :
    ∫ a in (13 / 94 : ℝ)..(309581 / 1880000), chenD1G (289 / 1000) a ≤ (136989001 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 612079 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_13
    (fun a ha => chenD1G_le (lo := 612079 / 3760000) (hi := 309581 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (64023727 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_15 :
    ∫ a in (13 / 94 : ℝ)..(125249 / 752000), chenD1G (289 / 1000) a ≤ (5828391 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 309581 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_14
    (fun a ha => chenD1G_le (lo := 309581 / 1880000) (hi := 125249 / 752000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (31839757 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_16 :
    ∫ a in (13 / 94 : ℝ)..(39583 / 235000), chenD1G (289 / 1000) a ≤ (15430453 / 100000000 : ℝ) :=
  (ChenMargin.chain_step (b := 125249 / 752000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_15
    (fun a ha => chenD1G_le (lo := 125249 / 752000) (hi := 39583 / 235000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1979191 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_17 :
    ∫ a in (13 / 94 : ℝ)..(640411 / 3760000), chenD1G (289 / 1000) a ≤ (162775801 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 39583 / 235000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_16
    (fun a ha => chenD1G_le (lo := 39583 / 235000) (hi := 640411 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (62987513 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_18 :
    ∫ a in (13 / 94 : ℝ)..(323747 / 1880000), chenD1G (289 / 1000) a ≤ (42781509 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 640411 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_17
    (fun a ha => chenD1G_le (lo := 640411 / 3760000) (hi := 323747 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (62639709 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_19 :
    ∫ a in (13 / 94 : ℝ)..(654577 / 3760000), chenD1G (289 / 1000) a ≤ (179357599 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 323747 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_18
    (fun a ha => chenD1G_le (lo := 323747 / 1880000) (hi := 654577 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6229069 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_20 :
    ∫ a in (13 / 94 : ℝ)..(33083 / 188000), chenD1G (289 / 1000) a ≤ (7498911 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 654577 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_19
    (fun a ha => chenD1G_le (lo := 654577 / 3760000) (hi := 33083 / 188000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (61940449 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_21 :
    ∫ a in (13 / 94 : ℝ)..(668743 / 3760000), chenD1G (289 / 1000) a ≤ (195473773 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 33083 / 188000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_20
    (fun a ha => chenD1G_le (lo := 33083 / 188000) (hi := 668743 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (61588977 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_22 :
    ∫ a in (13 / 94 : ℝ)..(337913 / 1880000), chenD1G (289 / 1000) a ≤ (25420341 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 668743 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_21
    (fun a ha => chenD1G_le (lo := 668743 / 3760000) (hi := 337913 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (30618133 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_23 :
    ∫ a in (13 / 94 : ℝ)..(682909 / 3760000), chenD1G (289 / 1000) a ≤ (26392713 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 337913 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_22
    (fun a ha => chenD1G_le (lo := 337913 / 1880000) (hi := 682909 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (30441153 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_24 :
    ∫ a in (13 / 94 : ℝ)..(86249 / 470000), chenD1G (289 / 1000) a ≤ (218812699 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 682909 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_23
    (fun a ha => chenD1G_le (lo := 682909 / 3760000) (hi := 86249 / 470000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (3782943 / 6250000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_25 :
    ∫ a in (13 / 94 : ℝ)..(27883 / 150400), chenD1G (289 / 1000) a ≤ (226377647 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 86249 / 470000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_24
    (fun a ha => chenD1G_le (lo := 86249 / 470000) (hi := 27883 / 150400) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (12034121 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_26 :
    ∫ a in (13 / 94 : ℝ)..(352079 / 1880000), chenD1G (289 / 1000) a ≤ (116919209 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 27883 / 150400) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_25
    (fun a ha => chenD1G_le (lo := 27883 / 150400) (hi := 352079 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (29906423 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_27 :
    ∫ a in (13 / 94 : ℝ)..(711241 / 3760000), chenD1G (289 / 1000) a ≤ (30149603 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 352079 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_26
    (fun a ha => chenD1G_le (lo := 352079 / 1880000) (hi := 711241 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (29726901 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_28 :
    ∫ a in (13 / 94 : ℝ)..(179581 / 940000), chenD1G (289 / 1000) a ≤ (248454619 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 711241 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_27
    (fun a ha => chenD1G_le (lo := 711241 / 3760000) (hi := 179581 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (11818693 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_29 :
    ∫ a in (13 / 94 : ℝ)..(725407 / 3760000), chenD1G (289 / 1000) a ≤ (127806751 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 179581 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_28
    (fun a ha => chenD1G_le (lo := 179581 / 940000) (hi := 725407 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2349273 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_30 :
    ∫ a in (13 / 94 : ℝ)..(73249 / 376000), chenD1G (289 / 1000) a ≤ (3283439 / 12500000 : ℝ) :=
  (ChenMargin.chain_step (b := 725407 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_29
    (fun a ha => chenD1G_le (lo := 725407 / 3760000) (hi := 73249 / 376000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (7296109 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_31 :
    ∫ a in (13 / 94 : ℝ)..(739573 / 3760000), chenD1G (289 / 1000) a ≤ (67410267 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 73249 / 376000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_30
    (fun a ha => chenD1G_le (lo := 73249 / 376000) (hi := 739573 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (14501149 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_32 :
    ∫ a in (13 / 94 : ℝ)..(23333 / 117500), chenD1G (289 / 1000) a ≤ (276512893 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 739573 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_31
    (fun a ha => chenD1G_le (lo := 739573 / 3760000) (hi := 23333 / 117500) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (57638989 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_33 :
    ∫ a in (13 / 94 : ℝ)..(16037 / 80000), chenD1G (289 / 1000) a ≤ (141646047 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 23333 / 117500) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_32
    (fun a ha => chenD1G_le (lo := 23333 / 117500) (hi := 16037 / 80000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (57272041 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_34 :
    ∫ a in (13 / 94 : ℝ)..(380411 / 1880000), chenD1G (289 / 1000) a ≤ (2319841 / 8000000 : ℝ) :=
  (ChenMargin.chain_step (b := 16037 / 80000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_33
    (fun a ha => chenD1G_le (lo := 16037 / 80000) (hi := 380411 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (56903741 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_35 :
    ∫ a in (13 / 94 : ℝ)..(153581 / 752000), chenD1G (289 / 1000) a ≤ (74144599 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 380411 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_34
    (fun a ha => chenD1G_le (lo := 380411 / 1880000) (hi := 153581 / 752000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (56534079 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_36 :
    ∫ a in (13 / 94 : ℝ)..(193747 / 940000), chenD1G (289 / 1000) a ≤ (12123531 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 153581 / 752000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_35
    (fun a ha => chenD1G_le (lo := 153581 / 752000) (hi := 193747 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (28081523 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_37 :
    ∫ a in (13 / 94 : ℝ)..(782071 / 3760000), chenD1G (289 / 1000) a ≤ (309511089 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 193747 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_36
    (fun a ha => chenD1G_le (lo := 193747 / 940000) (hi := 782071 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6973829 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_38 :
    ∫ a in (13 / 94 : ℝ)..(394577 / 1880000), chenD1G (289 / 1000) a ≤ (157924063 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 782071 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_37
    (fun a ha => chenD1G_le (lo := 782071 / 3760000) (hi := 394577 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2216673 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_39 :
    ∫ a in (13 / 94 : ℝ)..(796237 / 3760000), chenD1G (289 / 1000) a ≤ (80525159 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 394577 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_38
    (fun a ha => chenD1G_le (lo := 394577 / 1880000) (hi := 796237 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (11008323 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_40 :
    ∫ a in (13 / 94 : ℝ)..(20083 / 94000), chenD1G (289 / 1000) a ≤ (41033729 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 796237 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_39
    (fun a ha => chenD1G_le (lo := 796237 / 3760000) (hi := 20083 / 94000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1708281 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_41 :
    ∫ a in (13 / 94 : ℝ)..(810403 / 3760000), chenD1G (289 / 1000) a ≤ (334356893 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 20083 / 94000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_40
    (fun a ha => chenD1G_le (lo := 20083 / 94000) (hi := 810403 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (27143473 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_42 :
    ∫ a in (13 / 94 : ℝ)..(408743 / 1880000), chenD1G (289 / 1000) a ≤ (170181481 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 810403 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_41
    (fun a ha => chenD1G_le (lo := 810403 / 3760000) (hi := 408743 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10781493 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_43 :
    ∫ a in (13 / 94 : ℝ)..(824569 / 3760000), chenD1G (289 / 1000) a ≤ (6925783 / 20000000 : ℝ) :=
  (ChenMargin.chain_step (b := 408743 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_42
    (fun a ha => chenD1G_le (lo := 408743 / 1880000) (hi := 824569 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (26763269 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_44 :
    ∫ a in (13 / 94 : ℝ)..(207913 / 940000), chenD1G (289 / 1000) a ≤ (44017067 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 824569 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_43
    (fun a ha => chenD1G_le (lo := 824569 / 3760000) (hi := 207913 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10628831 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_45 :
    ∫ a in (13 / 94 : ℝ)..(167747 / 752000), chenD1G (289 / 1000) a ≤ (44738271 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 207913 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_44
    (fun a ha => chenD1G_le (lo := 207913 / 940000) (hi := 167747 / 752000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (3297519 / 6250000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_46 :
    ∫ a in (13 / 94 : ℝ)..(422909 / 1880000), chenD1G (289 / 1000) a ≤ (45449883 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 167747 / 752000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_45
    (fun a ha => chenD1G_le (lo := 167747 / 752000) (hi := 422909 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (26187487 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_47 :
    ∫ a in (13 / 94 : ℝ)..(852901 / 3760000), chenD1G (289 / 1000) a ≤ (369216213 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 422909 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_46
    (fun a ha => chenD1G_le (lo := 422909 / 1880000) (hi := 852901 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (51988153 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_48 :
    ∫ a in (13 / 94 : ℝ)..(53749 / 235000), chenD1G (289 / 1000) a ≤ (23422411 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 852901 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_47
    (fun a ha => chenD1G_le (lo := 852901 / 3760000) (hi := 53749 / 235000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (51599831 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_49 :
    ∫ a in (13 / 94 : ℝ)..(867067 / 3760000), chenD1G (289 / 1000) a ≤ (380227087 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 53749 / 235000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_48
    (fun a ha => chenD1G_le (lo := 53749 / 235000) (hi := 867067 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (25604997 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_50 :
    ∫ a in (13 / 94 : ℝ)..(17483 / 75200), chenD1G (289 / 1000) a ≤ (192811327 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 867067 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_49
    (fun a ha => chenD1G_le (lo := 867067 / 3760000) (hi := 17483 / 75200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6352329 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_51 :
    ∫ a in (13 / 94 : ℝ)..(881233 / 3760000), chenD1G (289 / 1000) a ≤ (195473079 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 17483 / 75200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_50
    (fun a ha => chenD1G_le (lo := 17483 / 75200) (hi := 881233 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (12606433 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_52 :
    ∫ a in (13 / 94 : ℝ)..(222079 / 940000), chenD1G (289 / 1000) a ≤ (198099229 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 881233 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_51
    (fun a ha => chenD1G_le (lo := 881233 / 3760000) (hi := 222079 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (25015641 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_53 :
    ∫ a in (13 / 94 : ℝ)..(895399 / 3760000), chenD1G (289 / 1000) a ≤ (200690193 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 222079 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_52
    (fun a ha => chenD1G_le (lo := 222079 / 940000) (hi := 895399 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (4963527 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_54 :
    ∫ a in (13 / 94 : ℝ)..(451241 / 1880000), chenD1G (289 / 1000) a ≤ (406492753 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 895399 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_53
    (fun a ha => chenD1G_le (lo := 895399 / 3760000) (hi := 451241 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (12309421 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_55 :
    ∫ a in (13 / 94 : ℝ)..(181913 / 752000), chenD1G (289 / 1000) a ≤ (205768173 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 451241 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_54
    (fun a ha => chenD1G_le (lo := 451241 / 1880000) (hi := 181913 / 752000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (48838511 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_56 :
    ∫ a in (13 / 94 : ℝ)..(114581 / 470000), chenD1G (289 / 1000) a ≤ (41651193 / 100000000 : ℝ) :=
  (ChenMargin.chain_step (b := 181913 / 752000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_55
    (fun a ha => chenD1G_le (lo := 181913 / 752000) (hi := 114581 / 470000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (24218869 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_57 :
    ∫ a in (13 / 94 : ℝ)..(923731 / 3760000), chenD1G (289 / 1000) a ≤ (1685681 / 4000000 : ℝ) :=
  (ChenMargin.chain_step (b := 114581 / 470000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_56
    (fun a ha => chenD1G_le (lo := 114581 / 470000) (hi := 923731 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6004419 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_58 :
    ∫ a in (13 / 94 : ℝ)..(465407 / 1880000), chenD1G (289 / 1000) a ≤ (426262029 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 923731 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_57
    (fun a ha => chenD1G_le (lo := 923731 / 3760000) (hi := 465407 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2381567 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_59 :
    ∫ a in (13 / 94 : ℝ)..(937897 / 3760000), chenD1G (289 / 1000) a ≤ (431037971 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 465407 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_58
    (fun a ha => chenD1G_le (lo := 465407 / 1880000) (hi := 937897 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (4722569 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_60 :
    ∫ a in (13 / 94 : ℝ)..(47249 / 188000), chenD1G (289 / 1000) a ≤ (435748759 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 937897 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_59
    (fun a ha => chenD1G_le (lo := 937897 / 3760000) (hi := 47249 / 188000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (11704597 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_61 :
    ∫ a in (13 / 94 : ℝ)..(952063 / 3760000), chenD1G (289 / 1000) a ≤ (220197529 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 47249 / 188000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_60
    (fun a ha => chenD1G_le (lo := 47249 / 188000) (hi := 952063 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (46409419 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_62 :
    ∫ a in (13 / 94 : ℝ)..(479573 / 1880000), chenD1G (289 / 1000) a ≤ (222488757 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 952063 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_61
    (fun a ha => chenD1G_le (lo := 952063 / 3760000) (hi := 479573 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (45998771 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_63 :
    ∫ a in (13 / 94 : ℝ)..(966229 / 3760000), chenD1G (289 / 1000) a ≤ (89899351 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 479573 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_62
    (fun a ha => chenD1G_le (lo := 479573 / 1880000) (hi := 966229 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (4558643 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_64 :
    ∫ a in (13 / 94 : ℝ)..(7604 / 29375), chenD1G (289 / 1000) a ≤ (28372087 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 966229 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_63
    (fun a ha => chenD1G_le (lo := 966229 / 3760000) (hi := 7604 / 29375) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (22586191 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_65 :
    ∫ a in (13 / 94 : ℝ)..(196079 / 752000), chenD1G (289 / 1000) a ≤ (229174009 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 7604 / 29375) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_64
    (fun a ha => chenD1G_le (lo := 7604 / 29375) (hi := 196079 / 752000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (11189153 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_66 :
    ∫ a in (13 / 94 : ℝ)..(493739 / 1880000), chenD1G (289 / 1000) a ≤ (46268121 / 100000000 : ℝ) :=
  (ChenMargin.chain_step (b := 196079 / 752000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_65
    (fun a ha => chenD1G_le (lo := 196079 / 752000) (hi := 493739 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (44339107 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_67 :
    ∫ a in (13 / 94 : ℝ)..(994561 / 3760000), chenD1G (289 / 1000) a ≤ (58369191 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 493739 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_66
    (fun a ha => chenD1G_le (lo := 493739 / 1880000) (hi := 994561 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (43919851 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_68 :
    ∫ a in (13 / 94 : ℝ)..(250411 / 940000), chenD1G (289 / 1000) a ≤ (471165517 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 994561 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_67
    (fun a ha => chenD1G_le (lo := 994561 / 3760000) (hi := 250411 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (4349883 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_69 :
    ∫ a in (13 / 94 : ℝ)..(1008727 / 3760000), chenD1G (289 / 1000) a ≤ (237658853 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 250411 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_68
    (fun a ha => chenD1G_le (lo := 250411 / 940000) (hi := 1008727 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10769007 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_70 :
    ∫ a in (13 / 94 : ℝ)..(101581 / 376000), chenD1G (289 / 1000) a ≤ (479410609 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1008727 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_69
    (fun a ha => chenD1G_le (lo := 1008727 / 3760000) (hi := 101581 / 376000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5331429 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_71 :
    ∫ a in (13 / 94 : ℝ)..(1022893 / 3760000), chenD1G (289 / 1000) a ≤ (19337789 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 101581 / 376000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_70
    (fun a ha => chenD1G_le (lo := 101581 / 376000) (hi := 1022893 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1689001 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_72 :
    ∫ a in (13 / 94 : ℝ)..(128747 / 470000), chenD1G (289 / 1000) a ≤ (487420539 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1022893 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_71
    (fun a ha => chenD1G_le (lo := 1022893 / 3760000) (hi := 128747 / 470000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5224599 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_73 :
    ∫ a in (13 / 94 : ℝ)..(1037059 / 3760000), chenD1G (289 / 1000) a ≤ (491338523 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 128747 / 470000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_72
    (fun a ha => chenD1G_le (lo := 128747 / 470000) (hi := 1037059 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (41366717 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_74 :
    ∫ a in (13 / 94 : ℝ)..(522071 / 1880000), chenD1G (289 / 1000) a ≤ (495199133 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1037059 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_73
    (fun a ha => chenD1G_le (lo := 1037059 / 3760000) (hi := 522071 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (8186957 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_75 :
    ∫ a in (13 / 94 : ℝ)..(42049 / 150400), chenD1G (289 / 1000) a ≤ (499002813 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 522071 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_74
    (fun a ha => chenD1G_le (lo := 522071 / 1880000) (hi := 42049 / 150400) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (20250489 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_76 :
    ∫ a in (13 / 94 : ℝ)..(264577 / 940000), chenD1G (289 / 1000) a ≤ (100549999 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 42049 / 150400) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_75
    (fun a ha => chenD1G_le (lo := 42049 / 150400) (hi := 264577 / 940000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (20032641 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_77 :
    ∫ a in (13 / 94 : ℝ)..(1065391 / 3760000), chenD1G (289 / 1000) a ≤ (101288219 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 264577 / 940000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_76
    (fun a ha => chenD1G_le (lo := 264577 / 940000) (hi := 1065391 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (39627679 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_78 :
    ∫ a in (13 / 94 : ℝ)..(536237 / 1880000), chenD1G (289 / 1000) a ≤ (12751913 / 25000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1065391 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_77
    (fun a ha => chenD1G_le (lo := 1065391 / 3760000) (hi := 536237 / 1880000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (39188153 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_79 :
    ∫ a in (13 / 94 : ℝ)..(1079557 / 3760000), chenD1G (289 / 1000) a ≤ (256828331 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 536237 / 1880000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_78
    (fun a ha => chenD1G_le (lo := 536237 / 1880000) (hi := 1079557 / 3760000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (19373343 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d1_tab_80 :
    ∫ a in (13 / 94 : ℝ)..(289 / 1000), chenD1G (289 / 1000) a ≤ (517181903 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1079557 / 3760000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 94) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1394_d1_tab_79
    (fun a ha => chenD1G_le (lo := 1079557 / 3760000) (hi := 289 / 1000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (19151631 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₁(13 / 94, 289 / 1000)`**, from 80 steps: at most `0.517181903`. -/
theorem cm1394_delta1_le : chenDelta1Gen (13 / 94) (289 / 1000) ≤ (517181903 / 1000000000 : ℝ) := by
  rw [chenDelta1Gen_eq_D1G (by norm_num) (by norm_num) (by norm_num)]
  exact cm1394_d1_tab_80

/-! ### `δ₂(289 / 1000)`, 20 steps -/

theorem cm1394_d2_tab_0 :
    ∫ a in (289 / 1000 : ℝ)..(289 / 1000), ChenMargin8.chen8D2 a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm1394_d2_tab_1 :
    ∫ a in (289 / 1000 : ℝ)..(17473 / 60000), ChenMargin8.chen8D2 a ≤ (63813 / 15625000 : ℝ) :=
  (ChenMargin.chain_step (b := 289 / 1000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_0
    (fun a ha => chenD2G_le (lo := 289 / 1000) (hi := 17473 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (37857863 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_2 :
    ∫ a in (289 / 1000 : ℝ)..(8803 / 30000), ChenMargin8.chen8D2 a ≤ (3977089 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 17473 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_1
    (fun a ha => chenD2G_le (lo := 17473 / 60000) (hi := 8803 / 30000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (36037667 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_3 :
    ∫ a in (289 / 1000 : ℝ)..(5913 / 20000), ChenMargin8.chen8D2 a ≤ (11611947 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8803 / 30000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_2
    (fun a ha => chenD2G_le (lo := 8803 / 30000) (hi := 5913 / 20000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (4276499 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_4 :
    ∫ a in (289 / 1000 : ℝ)..(1117 / 3750), ChenMargin8.chen8D2 a ≤ (376469 / 25000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5913 / 20000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_3
    (fun a ha => chenD2G_le (lo := 5913 / 20000) (hi := 1117 / 3750) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (32380507 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_5 :
    ∫ a in (289 / 1000 : ℝ)..(3601 / 12000), ChenMargin8.chen8D2 a ≤ (3659191 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1117 / 3750) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_4
    (fun a ha => chenD2G_le (lo := 1117 / 3750) (hi := 3601 / 12000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (30542877 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_6 :
    ∫ a in (289 / 1000 : ℝ)..(3023 / 10000), ChenMargin8.chen8D2 a ≤ (5331197 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3601 / 12000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_5
    (fun a ha => chenD2G_le (lo := 3601 / 12000) (hi := 3023 / 10000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (14349379 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_7 :
    ∫ a in (289 / 1000 : ℝ)..(18271 / 60000), ChenMargin8.chen8D2 a ≤ (24146433 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3023 / 10000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_6
    (fun a ha => chenD2G_le (lo := 3023 / 10000) (hi := 18271 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (26847801 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_8 :
    ∫ a in (289 / 1000 : ℝ)..(4601 / 15000), ChenMargin8.chen8D2 a ≤ (13380991 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 18271 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_7
    (fun a ha => chenD2G_le (lo := 18271 / 60000) (hi := 4601 / 15000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (24989649 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_9 :
    ∫ a in (289 / 1000 : ℝ)..(6179 / 20000), ChenMargin8.chen8D2 a ≤ (911639 / 31250000 : ℝ) :=
  (ChenMargin.chain_step (b := 4601 / 15000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_8
    (fun a ha => chenD2G_le (lo := 4601 / 15000) (hi := 6179 / 20000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (722623 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_10 :
    ∫ a in (289 / 1000 : ℝ)..(1867 / 6000), ChenMargin8.chen8D2 a ≤ (7844691 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6179 / 20000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_9
    (fun a ha => chenD2G_le (lo := 6179 / 20000) (hi := 1867 / 6000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (21250291 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_11 :
    ∫ a in (289 / 1000 : ℝ)..(18803 / 60000), ChenMargin8.chen8D2 a ≤ (6676357 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1867 / 6000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_10
    (fun a ha => chenD2G_le (lo := 1867 / 6000) (hi := 18803 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (1936833 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_12 :
    ∫ a in (289 / 1000 : ℝ)..(789 / 2500), ChenMargin8.chen8D2 a ≤ (35182287 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 18803 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_11
    (fun a ha => chenD2G_le (lo := 18803 / 60000) (hi := 789 / 2500) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (546177 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_13 :
    ∫ a in (289 / 1000 : ℝ)..(19069 / 60000), ChenMargin8.chen8D2 a ≤ (36780969 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 789 / 2500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_12
    (fun a ha => chenD2G_le (lo := 789 / 2500) (hi := 19069 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (15577891 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_14 :
    ∫ a in (289 / 1000 : ℝ)..(9601 / 30000), ChenMargin8.chen8D2 a ≤ (38178453 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 19069 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_13
    (fun a ha => chenD2G_le (lo := 19069 / 60000) (hi := 9601 / 30000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (68343 / 500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_15 :
    ∫ a in (289 / 1000 : ℝ)..(1289 / 4000), ChenMargin8.chen8D2 a ≤ (19687641 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9601 / 30000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_14
    (fun a ha => chenD2G_le (lo := 9601 / 30000) (hi := 1289 / 4000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (1468671 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_16 :
    ∫ a in (289 / 1000 : ℝ)..(4867 / 15000), ChenMargin8.chen8D2 a ≤ (10092981 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1289 / 4000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_15
    (fun a ha => chenD2G_le (lo := 1289 / 4000) (hi := 4867 / 15000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (9819761 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_17 :
    ∫ a in (289 / 1000 : ℝ)..(19601 / 60000), ChenMargin8.chen8D2 a ≤ (321631 / 7812500 : ℝ) :=
  (ChenMargin.chain_step (b := 4867 / 15000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_16
    (fun a ha => chenD2G_le (lo := 4867 / 15000) (hi := 19601 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (3939667 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_18 :
    ∫ a in (289 / 1000 : ℝ)..(3289 / 10000), ChenMargin8.chen8D2 a ≤ (41766127 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 19601 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_17
    (fun a ha => chenD2G_le (lo := 19601 / 60000) (hi := 3289 / 10000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (47421 / 800000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_19 :
    ∫ a in (289 / 1000 : ℝ)..(19867 / 60000), ChenMargin8.chen8D2 a ≤ (8432847 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3289 / 10000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_18
    (fun a ha => chenD2G_le (lo := 3289 / 10000) (hi := 19867 / 60000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (3964161 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1394_d2_tab_20 :
    ∫ a in (289 / 1000 : ℝ)..(1 / 3), ChenMargin8.chen8D2 a ≤ (169453 / 4000000 : ℝ) :=
  (ChenMargin.chain_step (b := 19867 / 60000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1394_d2_tab_19
    (fun a ha => chenD2G_le (lo := 19867 / 60000) (hi := 1 / 3) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (397691 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₂(289 / 1000)`**, from 20 steps: at most `0.042363250`. -/
theorem cm1394_delta2_le : chenDelta2Gen (289 / 1000) ≤ (169453 / 4000000 : ℝ) := by
  rw [chenDelta2Gen_eq_D2 (by norm_num) (by norm_num)]
  exact cm1394_d2_tab_20

/-! ### The comparison -/

/-- **Chen's constant comparison at `(13 / 94, 289 / 1000)`**:
`1 / 200 ⩽ M(13 / 94, 289 / 1000, 1/1000)`. Unconditional; the interval value is `≈ 0.00518 (lower bound from the step tables)`.
A margin, not the endpoint. -/
theorem chenMargin1394_ge : (1 / 200 : ℝ) ≤ chenMarginGen (13 / 94) (289 / 1000) (1 / 1000) := by
  unfold chenMarginGen
  simp only [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num]
  rw [cm1394_S2_eq, cm1394_arg]
  have hF : sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact sieveF0_of_le (by norm_num)
  rw [hF]
  have h1 := cm1394_sieveSmallF0_ge
  have h2 := cm1394_log_S2_le
  have h3 := cm1394_delta1_le
  have h4 := cm1394_delta2_le
  have h2' : Real.log (1633139 / 455000) / (23453 / 6500) ≤ (127796179 / 100000000 : ℝ) / (23453 / 6500) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.ChenMargin1394
