import PsiQ2.SophieGermain.LowerBound.ChenNumericsGen

/-!
# Brief 102: Chen's constant comparison at `(α, β) = (13 / 96, 29 / 100)`

This file proves `1 / 200 ⩽ chenMarginGen (13 / 96) (29 / 100) (1/1000)` (`chenMargin1396_ge`), the exact
margin (with the densities `δ₁`, `δ₂`) at sifting exponent `α = 13 / 96`, switching exponent
`β = 29 / 100` and sieve level `x^{499/1000}`, as Brief 97's `chenMargin8_ge` does at
`(1/8, 3/10)`. The branches (our analysis, checked here in Lean):
* `θ/α = 3.684923`, in `[2, 4]`, so `f₀(θ/α) = log(θ/α − 1)/(θ/α)` (`cm1396_sieveSmallF0_ge`);
* on `t ∈ [α, β]` the argument `(θ − t)/α` lies in `[1.5434, 2.6849] ⊆ [1, 3]`, so `F₀ = 1/u` and
  the `S₂` integral has the closed form of `ChenNumericsGen.chenS2_integral_eq`;
* the switched coefficient is `6α·F₀(2.994) = 6α/2.994`;
* `δ₁` and `δ₂` are bounded by upper step sums, 40 and 10 equal steps, with rational upper
  bounds for `log` (`cm1396_delta1_le`, `cm1396_delta2_le`).

The interval value (`tools/chen_exponent/frontier.py`) is `≈ 0.00762`. **Unconditional**, an
inequality about explicit real functions; by itself it makes no statement about primes. The
count needs the margin with the grid densities instead (the grid file of this instance).
-/

namespace PsiQ2.ChenMargin1396

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral
  PsiQ2.ChenNumericsGen

/-! ### The main term -/

theorem cm1396_arg : (499 / 1000 : ℝ) / (13 / 96) = 5988 / 1625 := by norm_num

/-- `f₀(θ/α) ⩾ 2·0.49382603/(θ/α)`, on the branch `f₀(s) = log(s − 1)/s`. -/
theorem cm1396_sieveSmallF0_ge :
    2 * (49382603 / 100000000 : ℝ) / (5988 / 1625) ≤ sieveSmallF0 (5988 / 1625) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * (49382603 / 100000000 : ℝ) ≤ Real.log (5988 / 1625 - 1) := by
    rw [show (5988 / 1625 : ℝ) - 1 = 4363 / 1625 by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-! ### The `S₂` integral -/

theorem cm1396_S2_arg :
    (29 / 100 : ℝ) * (499 / 1000 - 13 / 96) / (13 / 96 * (499 / 1000 - 29 / 100)) =
      253054 / 67925 := by norm_num

/-- `log(253054 / 67925) ⩽ 1052159 / 800000`. -/
theorem cm1396_log_S2_le : Real.log (253054 / 67925) ≤ (1052159 / 800000 : ℝ) :=
  log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])

/-- **The `S₂` integral at `(13 / 96, 29 / 100)`**, from `chenS2_integral_eq`. -/
theorem cm1396_S2_eq :
    ∫ t in (13 / 96 : ℝ)..(29 / 100), sieveF0 ((499 / 1000 - t) / (13 / 96)) / t =
      Real.log (253054 / 67925) / (5988 / 1625) := by
  rw [chenS2_integral_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num), cm1396_S2_arg,
    cm1396_arg]

/-! ### `δ₁(13 / 96, 29 / 100)`, 40 steps -/

theorem cm1396_d1_tab_0 :
    ∫ a in (13 / 96 : ℝ)..(13 / 96), chenD1G (29 / 100) a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm1396_d1_tab_1 :
    ∫ a in (13 / 96 : ℝ)..(4457 / 32000), chenD1G (29 / 100) a ≤ (22569923 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 13 / 96) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_0
    (fun a ha => chenD1G_le (lo := 13 / 96) (hi := 4457 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (34188211 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_2 :
    ∫ a in (13 / 96 : ℝ)..(6871 / 48000), chenD1G (29 / 100) a ≤ (44394581 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4457 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_1
    (fun a ha => chenD1G_le (lo := 4457 / 32000) (hi := 6871 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (67701561 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_3 :
    ∫ a in (13 / 96 : ℝ)..(14113 / 96000), chenD1G (29 / 100) a ≤ (2620469 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6871 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_2
    (fun a ha => chenD1G_le (lo := 6871 / 48000) (hi := 14113 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13404423 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_4 :
    ∫ a in (13 / 96 : ℝ)..(1207 / 8000), chenD1G (29 / 100) a ≤ (42978039 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 14113 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_3
    (fun a ha => chenD1G_le (lo := 14113 / 96000) (hi := 1207 / 8000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (66338021 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_5 :
    ∫ a in (13 / 96 : ℝ)..(2971 / 19200), chenD1G (29 / 100) a ≤ (2643991 / 25000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1207 / 8000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_4
    (fun a ha => chenD1G_le (lo := 1207 / 8000) (hi := 2971 / 19200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32824607 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_6 :
    ∫ a in (13 / 96 : ℝ)..(7613 / 48000), chenD1G (29 / 100) a ≤ (62475981 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2971 / 19200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_5
    (fun a ha => chenD1G_le (lo := 2971 / 19200) (hi := 7613 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (6495563 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_7 :
    ∫ a in (13 / 96 : ℝ)..(5199 / 32000), chenD1G (29 / 100) a ≤ (2243131 / 15625000 : ℝ) :=
  (ChenMargin.chain_step (b := 7613 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_6
    (fun a ha => chenD1G_le (lo := 7613 / 48000) (hi := 5199 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32128601 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_8 :
    ∫ a in (13 / 96 : ℝ)..(499 / 3000), chenD1G (29 / 100) a ≤ (161610241 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5199 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_7
    (fun a ha => chenD1G_le (lo := 5199 / 32000) (hi := 499 / 3000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (31776931 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_9 :
    ∫ a in (13 / 96 : ℝ)..(16339 / 96000), chenD1G (29 / 100) a ≤ (179125051 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 499 / 3000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_8
    (fun a ha => chenD1G_le (lo := 499 / 3000) (hi := 16339 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (3142277 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_10 :
    ∫ a in (13 / 96 : ℝ)..(557 / 3200), chenD1G (29 / 100) a ≤ (7845067 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 16339 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_9
    (fun a ha => chenD1G_le (lo := 16339 / 96000) (hi := 557 / 3200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (15533041 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_11 :
    ∫ a in (13 / 96 : ℝ)..(17081 / 96000), chenD1G (29 / 100) a ≤ (212635467 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 557 / 3200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_10
    (fun a ha => chenD1G_le (lo := 557 / 3200) (hi := 17081 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (61413663 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_12 :
    ∫ a in (13 / 96 : ℝ)..(4363 / 24000), chenD1G (29 / 100) a ≤ (142919 / 625000 : ℝ) :=
  (ChenMargin.chain_step (b := 17081 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_11
    (fun a ha => chenD1G_le (lo := 17081 / 96000) (hi := 4363 / 24000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (30344981 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_13 :
    ∫ a in (13 / 96 : ℝ)..(5941 / 32000), chenD1G (29 / 100) a ≤ (48849837 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4363 / 24000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_12
    (fun a ha => chenD1G_le (lo := 4363 / 24000) (hi := 5941 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (29980493 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_14 :
    ∫ a in (13 / 96 : ℝ)..(9097 / 48000), chenD1G (29 / 100) a ≤ (64847093 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5941 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_13
    (fun a ha => chenD1G_le (lo := 5941 / 32000) (hi := 9097 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1850833 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_15 :
    ∫ a in (13 / 96 : ℝ)..(3713 / 19200), chenD1G (29 / 100) a ≤ (137051723 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9097 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_14
    (fun a ha => chenD1G_le (lo := 9097 / 48000) (hi := 3713 / 19200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (29243447 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_16 :
    ∫ a in (13 / 96 : ℝ)..(789 / 4000), chenD1G (29 / 100) a ≤ (288408907 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3713 / 19200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_15
    (fun a ha => chenD1G_le (lo := 3713 / 19200) (hi := 789 / 4000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (57741619 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_17 :
    ∫ a in (13 / 96 : ℝ)..(19307 / 96000), chenD1G (29 / 100) a ≤ (302318349 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 789 / 4000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_16
    (fun a ha => chenD1G_le (lo := 789 / 4000) (hi := 19307 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (14247687 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_18 :
    ∫ a in (13 / 96 : ℝ)..(9839 / 48000), chenD1G (29 / 100) a ≤ (19740283 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 19307 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_17
    (fun a ha => chenD1G_le (lo := 19307 / 96000) (hi := 9839 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (14058549 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_19 :
    ∫ a in (13 / 96 : ℝ)..(6683 / 32000), chenD1G (29 / 100) a ≤ (328999421 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9839 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_18
    (fun a ha => chenD1G_le (lo := 9839 / 48000) (hi := 6683 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13867969 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_20 :
    ∫ a in (13 / 96 : ℝ)..(1021 / 4800), chenD1G (29 / 100) a ≤ (68358857 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6683 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_19
    (fun a ha => chenD1G_le (lo := 6683 / 32000) (hi := 1021 / 4800) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (54703701 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_21 :
    ∫ a in (13 / 96 : ℝ)..(20791 / 96000), chenD1G (29 / 100) a ≤ (70847941 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1021 / 4800) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_20
    (fun a ha => chenD1G_le (lo := 1021 / 4800) (hi := 20791 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (53929579 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_22 :
    ∫ a in (13 / 96 : ℝ)..(3527 / 16000), chenD1G (29 / 100) a ≤ (91586411 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 20791 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_21
    (fun a ha => chenD1G_le (lo := 20791 / 96000) (hi := 3527 / 16000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (26574709 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_23 :
    ∫ a in (13 / 96 : ℝ)..(21533 / 96000), chenD1G (29 / 100) a ≤ (189060741 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3527 / 16000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_22
    (fun a ha => chenD1G_le (lo := 3527 / 16000) (hi := 21533 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (26181561 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_24 :
    ∫ a in (13 / 96 : ℝ)..(1369 / 6000), chenD1G (29 / 100) a ≤ (77915211 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 21533 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_23
    (fun a ha => chenD1G_le (lo := 21533 / 96000) (hi := 1369 / 6000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (25785297 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_25 :
    ∫ a in (13 / 96 : ℝ)..(297 / 1280), chenD1G (29 / 100) a ≤ (400717691 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1369 / 6000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_24
    (fun a ha => chenD1G_le (lo := 1369 / 6000) (hi := 297 / 1280) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10154347 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_26 :
    ∫ a in (13 / 96 : ℝ)..(11323 / 48000), chenD1G (29 / 100) a ≤ (411554243 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 297 / 1280) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_25
    (fun a ha => chenD1G_le (lo := 297 / 1280) (hi := 11323 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (12491611 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_27 :
    ∫ a in (13 / 96 : ℝ)..(23017 / 96000), chenD1G (29 / 100) a ≤ (84418623 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 11323 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_26
    (fun a ha => chenD1G_le (lo := 11323 / 48000) (hi := 23017 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (24577307 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_28 :
    ∫ a in (13 / 96 : ℝ)..(1949 / 8000), chenD1G (29 / 100) a ≤ (216170647 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 23017 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_27
    (fun a ha => chenD1G_le (lo := 23017 / 96000) (hi := 1949 / 8000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2416807 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_29 :
    ∫ a in (13 / 96 : ℝ)..(23759 / 96000), chenD1G (29 / 100) a ≤ (44230537 / 100000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1949 / 8000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_28
    (fun a ha => chenD1G_le (lo := 1949 / 8000) (hi := 23759 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (47510911 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_30 :
    ∫ a in (13 / 96 : ℝ)..(2413 / 9600), chenD1G (29 / 100) a ≤ (225995781 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 23759 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_29
    (fun a ha => chenD1G_le (lo := 23759 / 96000) (hi := 2413 / 9600) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1458713 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_31 :
    ∫ a in (13 / 96 : ℝ)..(8167 / 32000), chenD1G (29 / 100) a ≤ (230702869 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2413 / 9600) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_30
    (fun a ha => chenD1G_le (lo := 2413 / 9600) (hi := 8167 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (45839739 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_32 :
    ∫ a in (13 / 96 : ℝ)..(3109 / 12000), chenD1G (29 / 100) a ≤ (94110687 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8167 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_31
    (fun a ha => chenD1G_le (lo := 8167 / 32000) (hi := 3109 / 12000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (22496781 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_33 :
    ∫ a in (13 / 96 : ℝ)..(25243 / 96000), chenD1G (29 / 100) a ≤ (3835519 / 8000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3109 / 12000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_32
    (fun a ha => chenD1G_le (lo := 3109 / 12000) (hi := 25243 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (44140163 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_34 :
    ∫ a in (13 / 96 : ℝ)..(4269 / 16000), chenD1G (29 / 100) a ≤ (488069983 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 25243 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_33
    (fun a ha => chenD1G_le (lo := 25243 / 96000) (hi := 4269 / 16000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (43279419 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_35 :
    ∫ a in (13 / 96 : ℝ)..(5197 / 19200), chenD1G (29 / 100) a ≤ (496448401 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4269 / 16000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_34
    (fun a ha => chenD1G_le (lo := 4269 / 16000) (hi := 5197 / 19200) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (42411201 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_36 :
    ∫ a in (13 / 96 : ℝ)..(6589 / 24000), chenD1G (29 / 100) a ≤ (252289753 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5197 / 19200) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_35
    (fun a ha => chenD1G_le (lo := 5197 / 19200) (hi := 6589 / 24000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2076769 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_37 :
    ∫ a in (13 / 96 : ℝ)..(8909 / 32000), chenD1G (29 / 100) a ≤ (64058427 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6589 / 24000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_36
    (fun a ha => chenD1G_le (lo := 6589 / 24000) (hi := 8909 / 32000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2032591 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_38 :
    ∫ a in (13 / 96 : ℝ)..(13549 / 48000), chenD1G (29 / 100) a ≤ (65014501 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8909 / 32000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_37
    (fun a ha => chenD1G_le (lo := 8909 / 32000) (hi := 13549 / 48000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (39760383 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_39 :
    ∫ a in (13 / 96 : ℝ)..(27469 / 96000), chenD1G (29 / 100) a ≤ (527528927 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 13549 / 48000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_38
    (fun a ha => chenD1G_le (lo := 13549 / 48000) (hi := 27469 / 96000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (38860929 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d1_tab_40 :
    ∫ a in (13 / 96 : ℝ)..(29 / 100), chenD1G (29 / 100) a ≤ (133677399 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 27469 / 96000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 13 / 96) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm1396_d1_tab_39
    (fun a ha => chenD1G_le (lo := 27469 / 96000) (hi := 29 / 100) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (37953311 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₁(13 / 96, 29 / 100)`**, from 40 steps: at most `0.534709596`. -/
theorem cm1396_delta1_le : chenDelta1Gen (13 / 96) (29 / 100) ≤ (133677399 / 250000000 : ℝ) := by
  rw [chenDelta1Gen_eq_D1G (by norm_num) (by norm_num) (by norm_num)]
  exact cm1396_d1_tab_40

/-! ### `δ₂(29 / 100)`, 10 steps -/

theorem cm1396_d2_tab_0 :
    ∫ a in (29 / 100 : ℝ)..(29 / 100), ChenMargin8.chen8D2 a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm1396_d2_tab_1 :
    ∫ a in (29 / 100 : ℝ)..(883 / 3000), ChenMargin8.chen8D2 a ≤ (7794819 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 29 / 100) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_0
    (fun a ha => chenD2G_le (lo := 29 / 100) (hi := 883 / 3000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (37037379 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_2 :
    ∫ a in (29 / 100 : ℝ)..(112 / 375), ChenMargin8.chen8D2 a ≤ (14777579 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 883 / 3000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_1
    (fun a ha => chenD2G_le (lo := 883 / 3000) (hi := 112 / 375) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (33469101 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_3 :
    ∫ a in (29 / 100 : ℝ)..(303 / 1000), ChenMargin8.chen8D2 a ≤ (20958651 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 112 / 375) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_2
    (fun a ha => chenD2G_le (lo := 112 / 375) (hi := 303 / 1000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (29878097 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_4 :
    ∫ a in (29 / 100 : ℝ)..(461 / 1500), ChenMargin8.chen8D2 a ≤ (5269439 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 303 / 1000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_3
    (fun a ha => chenD2G_le (lo := 303 / 1000) (hi := 461 / 1500) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (26261811 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_5 :
    ∫ a in (29 / 100 : ℝ)..(187 / 600), ChenMargin8.chen8D2 a ≤ (6190237 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 461 / 1500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_4
    (fun a ha => chenD2G_le (lo := 461 / 1500) (hi := 187 / 600) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (22617583 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_6 :
    ∫ a in (29 / 100 : ℝ)..(79 / 250), ChenMargin8.chen8D2 a ≤ (8694359 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 187 / 600) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_5
    (fun a ha => chenD2G_le (lo := 187 / 600) (hi := 79 / 250) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (18942639 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_7 :
    ∫ a in (29 / 100 : ℝ)..(961 / 3000), ChenMargin8.chen8D2 a ≤ (37831619 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 79 / 250) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_6
    (fun a ha => chenD2G_le (lo := 79 / 250) (hi := 961 / 3000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (15234073 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_8 :
    ∫ a in (29 / 100 : ℝ)..(487 / 1500), ChenMargin8.chen8D2 a ≤ (40118271 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 961 / 3000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_7
    (fun a ha => chenD2G_le (lo := 961 / 3000) (hi := 487 / 1500) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (2297767 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_9 :
    ∫ a in (29 / 100 : ℝ)..(329 / 1000), ChenMargin8.chen8D2 a ≤ (20820401 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 487 / 1500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_8
    (fun a ha => chenD2G_le (lo := 487 / 1500) (hi := 329 / 1000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (7703709 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm1396_d2_tab_10 :
    ∫ a in (29 / 100 : ℝ)..(1 / 3), ChenMargin8.chen8D2 a ≤ (8480299 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 329 / 1000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm1396_d2_tab_9
    (fun a ha => chenD2G_le (lo := 329 / 1000) (hi := 1 / 3) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (3875299 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₂(29 / 100)`**, from 10 steps: at most `0.042401495`. -/
theorem cm1396_delta2_le : chenDelta2Gen (29 / 100) ≤ (8480299 / 200000000 : ℝ) := by
  rw [chenDelta2Gen_eq_D2 (by norm_num) (by norm_num)]
  exact cm1396_d2_tab_10

/-! ### The comparison -/

/-- **Chen's constant comparison at `(13 / 96, 29 / 100)`**:
`1 / 200 ⩽ M(13 / 96, 29 / 100, 1/1000)`. Unconditional; the interval value is `≈ 0.00762`.
A margin, not the endpoint. -/
theorem chenMargin1396_ge : (1 / 200 : ℝ) ≤ chenMarginGen (13 / 96) (29 / 100) (1 / 1000) := by
  unfold chenMarginGen
  simp only [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num]
  rw [cm1396_S2_eq, cm1396_arg]
  have hF : sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact sieveF0_of_le (by norm_num)
  rw [hF]
  have h1 := cm1396_sieveSmallF0_ge
  have h2 := cm1396_log_S2_le
  have h3 := cm1396_delta1_le
  have h4 := cm1396_delta2_le
  have h2' : Real.log (253054 / 67925) / (5988 / 1625) ≤ (1052159 / 800000 : ℝ) / (5988 / 1625) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.ChenMargin1396
