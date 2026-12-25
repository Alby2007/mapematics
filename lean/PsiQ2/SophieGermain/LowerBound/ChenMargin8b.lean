import PsiQ2.SophieGermain.LowerBound.ChenNumericsGen

/-!
# Brief 102: Chen's constant comparison at `(α, β) = (1 / 8, 147 / 500)`

This file proves `1 / 100 ⩽ chenMarginGen (1 / 8) (147 / 500) (1/1000)` (`chenMargin8b_ge`), the exact
margin (with the densities `δ₁`, `δ₂`) at sifting exponent `α = 1 / 8`, switching exponent
`β = 147 / 500` and sieve level `x^{499/1000}`, as Brief 97's `chenMargin8_ge` does at
`(1/8, 3/10)`. The branches (our analysis, checked here in Lean):
* `θ/α = 3.992000`, in `[2, 4]`, so `f₀(θ/α) = log(θ/α − 1)/(θ/α)` (`cm8b_sieveSmallF0_ge`);
* on `t ∈ [α, β]` the argument `(θ − t)/α` lies in `[1.6400, 2.9920] ⊆ [1, 3]`, so `F₀ = 1/u` and
  the `S₂` integral has the closed form of `ChenNumericsGen.chenS2_integral_eq`;
* the switched coefficient is `6α·F₀(2.994) = 6α/2.994`;
* `δ₁` and `δ₂` are bounded by upper step sums, 40 and 10 equal steps, with rational upper
  bounds for `log` (`cm8b_delta1_le`, `cm8b_delta2_le`).

The interval value (`tools/chen_exponent/frontier.py`) is `≈ 0.0122`. **Unconditional**, an
inequality about explicit real functions; by itself it makes no statement about primes. The
count needs the margin with the grid densities instead (the grid file of this instance).
-/

namespace PsiQ2.ChenMargin8b

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral
  PsiQ2.ChenNumericsGen

/-! ### The main term -/

theorem cm8b_arg : (499 / 1000 : ℝ) / (1 / 8) = 499 / 125 := by norm_num

/-- `f₀(θ/α) ⩾ 2·0.54797103/(θ/α)`, on the branch `f₀(s) = log(s − 1)/s`. -/
theorem cm8b_sieveSmallF0_ge :
    2 * (54797103 / 100000000 : ℝ) / (499 / 125) ≤ sieveSmallF0 (499 / 125) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * (54797103 / 100000000 : ℝ) ≤ Real.log (499 / 125 - 1) := by
    rw [show (499 / 125 : ℝ) - 1 = 374 / 125 by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-! ### The `S₂` integral -/

theorem cm8b_S2_arg :
    (147 / 500 : ℝ) * (499 / 1000 - 1 / 8) / (1 / 8 * (499 / 1000 - 147 / 500)) =
      109956 / 25625 := by norm_num

/-- `log(109956 / 25625) ⩽ 29130237 / 20000000`. -/
theorem cm8b_log_S2_le : Real.log (109956 / 25625) ≤ (29130237 / 20000000 : ℝ) :=
  log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])

/-- **The `S₂` integral at `(1 / 8, 147 / 500)`**, from `chenS2_integral_eq`. -/
theorem cm8b_S2_eq :
    ∫ t in (1 / 8 : ℝ)..(147 / 500), sieveF0 ((499 / 1000 - t) / (1 / 8)) / t =
      Real.log (109956 / 25625) / (499 / 125) := by
  rw [chenS2_integral_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num), cm8b_S2_arg,
    cm8b_arg]

/-! ### `δ₁(1 / 8, 147 / 500)`, 40 steps -/

theorem cm8b_d1_tab_0 :
    ∫ a in (1 / 8 : ℝ)..(1 / 8), chenD1G (147 / 500) a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm8b_d1_tab_1 :
    ∫ a in (1 / 8 : ℝ)..(5169 / 40000), chenD1G (147 / 500) a ≤ (26312663 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1 / 8) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_0
    (fun a ha => chenD1G_le (lo := 1 / 8) (hi := 5169 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (68117099 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_2 :
    ∫ a in (1 / 8 : ℝ)..(2669 / 20000), chenD1G (147 / 500) a ≤ (25807247 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5169 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_1
    (fun a ha => chenD1G_le (lo := 5169 / 40000) (hi := 2669 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (4211703 / 6250000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_3 :
    ∫ a in (1 / 8 : ℝ)..(5507 / 40000), chenD1G (147 / 500) a ≤ (75966117 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2669 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_2
    (fun a ha => chenD1G_le (lo := 2669 / 20000) (hi := 5507 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (66652031 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_4 :
    ∫ a in (1 / 8 : ℝ)..(1419 / 10000), chenD1G (147 / 500) a ≤ (99422497 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5507 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_3
    (fun a ha => chenD1G_le (lo := 5507 / 40000) (hi := 1419 / 10000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (8238921 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_5 :
    ∫ a in (1 / 8 : ℝ)..(1169 / 8000), chenD1G (147 / 500) a ≤ (61016807 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1419 / 10000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_4
    (fun a ha => chenD1G_le (lo := 1419 / 10000) (hi := 1169 / 8000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32582589 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_6 :
    ∫ a in (1 / 8 : ℝ)..(3007 / 20000), chenD1G (147 / 500) a ≤ (35961259 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1169 / 8000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_5
    (fun a ha => chenD1G_le (lo := 1169 / 8000) (hi := 3007 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (32206689 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_7 :
    ∫ a in (1 / 8 : ℝ)..(6183 / 40000), chenD1G (147 / 500) a ≤ (82449207 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3007 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_6
    (fun a ha => chenD1G_le (lo := 3007 / 20000) (hi := 6183 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (15913971 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_8 :
    ∫ a in (1 / 8 : ℝ)..(397 / 2500), chenD1G (147 / 500) a ≤ (185231907 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6183 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_7
    (fun a ha => chenD1G_le (lo := 6183 / 40000) (hi := 397 / 2500) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (62892607 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_9 :
    ∫ a in (1 / 8 : ℝ)..(6521 / 40000), chenD1G (147 / 500) a ≤ (25610069 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 397 / 2500) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_8
    (fun a ha => chenD1G_le (lo := 397 / 2500) (hi := 6521 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (3106173 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_10 :
    ∫ a in (1 / 8 : ℝ)..(669 / 4000), chenD1G (147 / 500) a ≤ (111938293 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6521 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_9
    (fun a ha => chenD1G_le (lo := 6521 / 40000) (hi := 669 / 4000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (239642 / 390625 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_11 :
    ∫ a in (1 / 8 : ℝ)..(6859 / 40000), chenD1G (147 / 500) a ≤ (9689989 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 669 / 4000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_10
    (fun a ha => chenD1G_le (lo := 669 / 4000) (hi := 6859 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (15141797 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_12 :
    ∫ a in (1 / 8 : ℝ)..(1757 / 10000), chenD1G (147 / 500) a ≤ (260027413 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 6859 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_11
    (fun a ha => chenD1G_le (lo := 6859 / 40000) (hi := 1757 / 10000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (29889937 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_13 :
    ∫ a in (1 / 8 : ℝ)..(7197 / 40000), chenD1G (147 / 500) a ≤ (277235037 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1757 / 10000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_12
    (fun a ha => chenD1G_le (lo := 1757 / 10000) (hi := 7197 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (7373289 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_14 :
    ∫ a in (1 / 8 : ℝ)..(3683 / 20000), chenD1G (147 / 500) a ≤ (293896117 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 7197 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_13
    (fun a ha => chenD1G_le (lo := 7197 / 40000) (hi := 3683 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (58186403 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_15 :
    ∫ a in (1 / 8 : ℝ)..(1507 / 8000), chenD1G (147 / 500) a ≤ (77508119 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 3683 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_14
    (fun a ha => chenD1G_le (lo := 3683 / 20000) (hi := 1507 / 8000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (57380043 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_16 :
    ∫ a in (1 / 8 : ℝ)..(963 / 5000), chenD1G (147 / 500) a ≤ (325664391 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1507 / 8000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_15
    (fun a ha => chenD1G_le (lo := 1507 / 8000) (hi := 963 / 5000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (7070891 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_17 :
    ∫ a in (1 / 8 : ℝ)..(7873 / 40000), chenD1G (147 / 500) a ≤ (85202681 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 963 / 5000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_16
    (fun a ha => chenD1G_le (lo := 963 / 5000) (hi := 7873 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (55747551 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_18 :
    ∫ a in (1 / 8 : ℝ)..(4021 / 20000), chenD1G (147 / 500) a ≤ (355489043 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 7873 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_17
    (fun a ha => chenD1G_le (lo := 7873 / 40000) (hi := 4021 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (54921201 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_19 :
    ∫ a in (1 / 8 : ℝ)..(8211 / 40000), chenD1G (147 / 500) a ≤ (369715727 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4021 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_18
    (fun a ha => chenD1G_le (lo := 4021 / 20000) (hi := 8211 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10817593 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_20 :
    ∫ a in (1 / 8 : ℝ)..(419 / 2000), chenD1G (147 / 500) a ≤ (23969129 / 62500000 : ℝ) :=
  (ChenMargin.chain_step (b := 8211 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_19
    (fun a ha => chenD1G_le (lo := 8211 / 40000) (hi := 419 / 2000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (53247729 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_21 :
    ∫ a in (1 / 8 : ℝ)..(8549 / 40000), chenD1G (147 / 500) a ≤ (198437167 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 419 / 2000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_20
    (fun a ha => chenD1G_le (lo := 419 / 2000) (hi := 8549 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (13100093 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_22 :
    ∫ a in (1 / 8 : ℝ)..(4359 / 20000), chenD1G (147 / 500) a ≤ (204916943 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 8549 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_21
    (fun a ha => chenD1G_le (lo := 8549 / 40000) (hi := 4359 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (25772887 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_23 :
    ∫ a in (1 / 8 : ℝ)..(8887 / 40000), chenD1G (147 / 500) a ≤ (422397211 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4359 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_22
    (fun a ha => chenD1G_le (lo := 4359 / 20000) (hi := 8887 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5068381 / 10000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_24 :
    ∫ a in (1 / 8 : ℝ)..(283 / 1250), chenD1G (147 / 500) a ≤ (27161 / 62500 : ℝ) :=
  (ChenMargin.chain_step (b := 8887 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_23
    (fun a ha => chenD1G_le (lo := 8887 / 40000) (hi := 283 / 1250) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (49814351 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_25 :
    ∫ a in (1 / 8 : ℝ)..(369 / 1600), chenD1G (147 / 500) a ≤ (89276241 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 283 / 1250) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_24
    (fun a ha => chenD1G_le (lo := 283 / 1250) (hi := 369 / 1600) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (24468633 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_26 :
    ∫ a in (1 / 8 : ℝ)..(4697 / 20000), chenD1G (147 / 500) a ≤ (457823089 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 369 / 1600) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_25
    (fun a ha => chenD1G_le (lo := 369 / 1600) (hi := 4697 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (2402621 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_27 :
    ∫ a in (1 / 8 : ℝ)..(9563 / 40000), chenD1G (147 / 500) a ≤ (58613909 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4697 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_26
    (fun a ha => chenD1G_le (lo := 4697 / 20000) (hi := 9563 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1886387 / 4000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_28 :
    ∫ a in (1 / 8 : ℝ)..(2433 / 10000), chenD1G (147 / 500) a ≤ (19186191 / 40000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9563 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_27
    (fun a ha => chenD1G_le (lo := 9563 / 40000) (hi := 2433 / 10000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (5782361 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_29 :
    ∫ a in (1 / 8 : ℝ)..(9901 / 40000), chenD1G (147 / 500) a ≤ (245031029 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2433 / 10000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_28
    (fun a ha => chenD1G_le (lo := 2433 / 10000) (hi := 9901 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (45349913 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_30 :
    ∫ a in (1 / 8 : ℝ)..(1007 / 4000), chenD1G (147 / 500) a ≤ (100028211 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 9901 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_29
    (fun a ha => chenD1G_le (lo := 9901 / 40000) (hi := 1007 / 4000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (222163 / 500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_31 :
    ∫ a in (1 / 8 : ℝ)..(10239 / 40000), chenD1G (147 / 500) a ≤ (63737401 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1007 / 4000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_30
    (fun a ha => chenD1G_le (lo := 1007 / 4000) (hi := 10239 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (21753397 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_32 :
    ∫ a in (1 / 8 : ℝ)..(1301 / 5000), chenD1G (147 / 500) a ≤ (259671747 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 10239 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_31
    (fun a ha => chenD1G_le (lo := 10239 / 40000) (hi := 1301 / 5000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (42572337 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_33 :
    ∫ a in (1 / 8 : ℝ)..(10577 / 40000), chenD1G (147 / 500) a ≤ (105696091 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1301 / 5000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_32
    (fun a ha => chenD1G_le (lo := 1301 / 5000) (hi := 10577 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (20814533 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_34 :
    ∫ a in (1 / 8 : ℝ)..(5373 / 20000), chenD1G (147 / 500) a ≤ (26865811 / 50000000 : ℝ) :=
  (ChenMargin.chain_step (b := 10577 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_33
    (fun a ha => chenD1G_le (lo := 10577 / 40000) (hi := 5373 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (10169203 / 25000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_35 :
    ∫ a in (1 / 8 : ℝ)..(2183 / 8000), chenD1G (147 / 500) a ≤ (545856529 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5373 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_34
    (fun a ha => chenD1G_le (lo := 5373 / 20000) (hi := 2183 / 8000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (39715403 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_36 :
    ∫ a in (1 / 8 : ℝ)..(2771 / 10000), chenD1G (147 / 500) a ≤ (277053377 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2183 / 8000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_35
    (fun a ha => chenD1G_le (lo := 2183 / 8000) (hi := 2771 / 10000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (38744661 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_37 :
    ∫ a in (1 / 8 : ℝ)..(11253 / 40000), chenD1G (147 / 500) a ≤ (140517979 / 250000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2771 / 10000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_36
    (fun a ha => chenD1G_le (lo := 2771 / 10000) (hi := 11253 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (37764403 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_38 :
    ∫ a in (1 / 8 : ℝ)..(5711 / 20000), chenD1G (147 / 500) a ≤ (113951341 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 11253 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_37
    (fun a ha => chenD1G_le (lo := 11253 / 40000) (hi := 5711 / 20000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (36774441 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_39 :
    ∫ a in (1 / 8 : ℝ)..(11591 / 40000), chenD1G (147 / 500) a ≤ (115433099 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 5711 / 20000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_38
    (fun a ha => chenD1G_le (lo := 5711 / 20000) (hi := 11591 / 40000) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (1788729 / 5000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d1_tab_40 :
    ∫ a in (1 / 8 : ℝ)..(147 / 500), chenD1G (147 / 500) a ≤ (292151179 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 11591 / 40000) (by norm_num) (by norm_num)
    (chenD1G_intervalIntegrable (lo := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) cm8b_d1_tab_39
    (fun a ha => chenD1G_le (lo := 11591 / 40000) (hi := 147 / 500) (by norm_num) (by norm_num)
      (by norm_num) ha (log_le_of_le_expPoly (r := (17382311 / 50000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₁(1 / 8, 147 / 500)`**, from 40 steps: at most `0.584302358`. -/
theorem cm8b_delta1_le : chenDelta1Gen (1 / 8) (147 / 500) ≤ (292151179 / 500000000 : ℝ) := by
  rw [chenDelta1Gen_eq_D1G (by norm_num) (by norm_num) (by norm_num)]
  exact cm8b_d1_tab_40

/-! ### `δ₂(147 / 500)`, 10 steps -/

theorem cm8b_d2_tab_0 :
    ∫ a in (147 / 500 : ℝ)..(147 / 500), ChenMargin8.chen8D2 a ≤ (0 : ℝ) := by
  rw [intervalIntegral.integral_same]

theorem cm8b_d2_tab_1 :
    ∫ a in (147 / 500 : ℝ)..(4469 / 15000), ChenMargin8.chen8D2 a ≤ (6394549 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 147 / 500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_0
    (fun a ha => chenD2G_le (lo := 147 / 500) (hi := 4469 / 15000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (33744359 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_2 :
    ∫ a in (147 / 500 : ℝ)..(566 / 1875), ChenMargin8.chen8D2 a ≤ (12127593 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 4469 / 15000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_1
    (fun a ha => chenD2G_le (lo := 4469 / 15000) (hi := 566 / 1875) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (30487511 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_3 :
    ∫ a in (147 / 500 : ℝ)..(1529 / 5000), ChenMargin8.chen8D2 a ≤ (8603067 / 500000000 : ℝ) :=
  (ChenMargin.chain_step (b := 566 / 1875) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_2
    (fun a ha => chenD2G_le (lo := 566 / 1875) (hi := 1529 / 5000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (27210197 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_4 :
    ∫ a in (147 / 500 : ℝ)..(2323 / 7500), ChenMargin8.chen8D2 a ≤ (4327273 / 200000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1529 / 5000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_3
    (fun a ha => chenD2G_le (lo := 1529 / 5000) (hi := 2323 / 7500) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (4782089 / 20000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_5 :
    ∫ a in (147 / 500 : ℝ)..(941 / 3000), ChenMargin8.chen8D2 a ≤ (3177961 / 125000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2323 / 7500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_4
    (fun a ha => chenD2G_le (lo := 2323 / 7500) (hi := 941 / 3000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (20586207 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_6 :
    ∫ a in (147 / 500 : ℝ)..(397 / 1250), ChenMargin8.chen8D2 a ≤ (28572723 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 941 / 3000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_5
    (fun a ha => chenD2G_le (lo := 941 / 3000) (hi := 397 / 1250) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (2154419 / 12500000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_7 :
    ∫ a in (147 / 500 : ℝ)..(4823 / 15000), ChenMargin8.chen8D2 a ≤ (777183 / 25000000 : ℝ) :=
  (ChenMargin.chain_step (b := 397 / 1250) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_6
    (fun a ha => chenD2G_le (lo := 397 / 1250) (hi := 4823 / 15000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (13855653 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_8 :
    ∫ a in (147 / 500 : ℝ)..(2441 / 7500), ChenMargin8.chen8D2 a ≤ (103033 / 3125000 : ℝ) :=
  (ChenMargin.chain_step (b := 4823 / 15000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_7
    (fun a ha => chenD2G_le (lo := 4823 / 15000) (hi := 2441 / 7500) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (10444781 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_9 :
    ∫ a in (147 / 500 : ℝ)..(1647 / 5000), ChenMargin8.chen8D2 a ≤ (855619 / 25000000 : ℝ) :=
  (ChenMargin.chain_step (b := 2441 / 7500) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_8
    (fun a ha => chenD2G_le (lo := 2441 / 7500) (hi := 1647 / 5000) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (218759 / 3125000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem cm8b_d2_tab_10 :
    ∫ a in (147 / 500 : ℝ)..(1 / 3), ChenMargin8.chen8D2 a ≤ (34851471 / 1000000000 : ℝ) :=
  (ChenMargin.chain_step (b := 1647 / 5000) (by norm_num) (by norm_num)
    (chenD2G_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) cm8b_d2_tab_9
    (fun a ha => chenD2G_le (lo := 1647 / 5000) (hi := 1 / 3) (by norm_num) (by norm_num) ha
      (log_le_of_le_expPoly (r := (8799 / 250000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **`δ₂(147 / 500)`**, from 10 steps: at most `0.034851471`. -/
theorem cm8b_delta2_le : chenDelta2Gen (147 / 500) ≤ (34851471 / 1000000000 : ℝ) := by
  rw [chenDelta2Gen_eq_D2 (by norm_num) (by norm_num)]
  exact cm8b_d2_tab_10

/-! ### The comparison -/

/-- **Chen's constant comparison at `(1 / 8, 147 / 500)`**:
`1 / 100 ⩽ M(1 / 8, 147 / 500, 1/1000)`. Unconditional; the interval value is `≈ 0.0122`.
A margin, not the endpoint. -/
theorem chenMargin8b_ge : (1 / 100 : ℝ) ≤ chenMarginGen (1 / 8) (147 / 500) (1 / 1000) := by
  unfold chenMarginGen
  simp only [show (1 / 2 - 1 / 1000 : ℝ) = 499 / 1000 by norm_num]
  rw [cm8b_S2_eq, cm8b_arg]
  have hF : sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact sieveF0_of_le (by norm_num)
  rw [hF]
  have h1 := cm8b_sieveSmallF0_ge
  have h2 := cm8b_log_S2_le
  have h3 := cm8b_delta1_le
  have h4 := cm8b_delta2_le
  have h2' : Real.log (109956 / 25625) / (499 / 125) ≤ (29130237 / 20000000 : ℝ) / (499 / 125) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.ChenMargin8b
