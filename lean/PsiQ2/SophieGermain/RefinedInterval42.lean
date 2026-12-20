import PsiQ2.SophieGermain.RefinedInterval40
import PsiQ2.SophieGermain.FamilyClosedForm
import Mathlib.Tactic

/-!
# Fixed dyadic intervals with the family denominator bound (Brief 42)

The fixed-interval packaging of Brief 40, with the strip-2 denominator
replaced by the family closed form of `FamilyClosedForm.lean`:
`L²/3 + famC1·L + famC0 − famCorr k` valid for `k ≥ 7`.  Since the new linear
coefficient `famC1` is positive, the surrogate's denominator lower bound uses
the lower decimal bound for `log 2` throughout.  Upper bounds only.
-/

namespace PsiQ2

/-- Positivity of the family closed-form denominator for `k ≥ 7`: the
quadratic term dominates the exponentially small correction. -/
theorem famD_pos (k : ℕ) (hk : 7 ≤ k) :
    0 < ((k : ℝ) * Real.log 2) ^ 2 / 3 + famC1 * ((k : ℝ) * Real.log 2) +
      famC0 - famCorr k := by
  have hl2l : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2u : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hf1l := famC1_gt
  have hf0l := famC0_gt
  have hcopu := cop6lin_lt
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := (k : ℝ) * Real.log 2 with hLdef
  have hLge : 7 * (0.6931471803 : ℝ) ≤ L := by
    have h1 : (7 : ℝ) * 0.6931471803 ≤ (k : ℝ) * Real.log 2 := by
      have h2 := mul_le_mul hk7 (le_of_lt hl2l) (by norm_num) (by positivity)
      exact h2
    exact h1
  have hLpos : 0 < L := by positivity
  have hcoppos := cop6lin_pos
  have hfacpos : 0 ≤ L / 9 + cop6lin := by positivity
  have hcorrle : famCorr k ≤ 28 * (1 / 2 : ℝ) ^ 7 * (L / 9 + 0.3088) := by
    unfold famCorr
    have hhalf : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 7 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hfacle : L / 9 + cop6lin ≤ L / 9 + 0.3088 := by linarith
    have hstep1 : 28 * (1 / 2 : ℝ) ^ k * (L / 9 + cop6lin) ≤
        28 * (1 / 2) ^ k * (L / 9 + 0.3088) := by
      have hnn : 0 ≤ 28 * (1 / 2 : ℝ) ^ k := by positivity
      exact mul_le_mul_of_nonneg_left hfacle hnn
    have hstep2 : 28 * (1 / 2 : ℝ) ^ k * (L / 9 + 0.3088) ≤
        28 * (1 / 2) ^ 7 * (L / 9 + 0.3088) := by
      have hfac2pos : 0 ≤ L / 9 + 0.3088 := by linarith
      have hmul : (1 / 2 : ℝ) ^ k * (L / 9 + 0.3088) ≤ (1 / 2) ^ 7 * (L / 9 + 0.3088) :=
        mul_le_mul_of_nonneg_right hhalf hfac2pos
      have h28nn : (0 : ℝ) ≤ 28 := by norm_num
      calc 28 * (1 / 2 : ℝ) ^ k * (L / 9 + 0.3088)
          = 28 * ((1 / 2 : ℝ) ^ k * (L / 9 + 0.3088)) := by ring
        _ ≤ 28 * ((1 / 2 : ℝ) ^ 7 * (L / 9 + 0.3088)) :=
          mul_le_mul_of_nonneg_left hmul h28nn
        _ = 28 * (1 / 2 : ℝ) ^ 7 * (L / 9 + 0.3088) := by ring
    exact hstep1.trans hstep2
  have hLsq : (7 * (0.6931471803 : ℝ)) ^ 2 ≤ L ^ 2 := by
    have h1 : (0 : ℝ) ≤ 7 * 0.6931471803 := by norm_num
    exact pow_le_pow_left₀ h1 hLge 2
  nlinarith [hcorrle, hLsq, hLge, hf1l, hf0l]

/-- The fixed-dyadic-interval constant with the family closed-form denominator
and the refined (polynomial) divisor error, parallel to
`fixedDyadicIntervalConstant40`. -/
noncomputable def fixedDyadicIntervalConstant42 (k a b : ℕ) : ℝ :=
  ((b : ℝ) * Real.log 2) ^ 2 /
      (((k : ℝ) * Real.log 2) ^ 2 / 3 + famC1 * ((k : ℝ) * Real.log 2) +
        famC0 - famCorr k) +
    (((((2 ^ k) ^ 2 : ℕ) : ℝ) *
          sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) +
        ((2 ^ k : ℕ) : ℝ) + 1) *
      ((b : ℝ) * Real.log 2) ^ 2) /
      ((2 ^ a : ℕ) : ℝ)

/-- The fixed-dyadic-interval packaging theorem with the family closed-form
denominator bound, parallel to `piSG_le_of_fixed_dyadic_interval_40`.
Requires `k ≥ 7` (the range of the closed form). -/
theorem piSG_le_of_fixed_dyadic_interval_42
    (x k a b : ℕ) {C : ℝ}
    (hk : 7 ≤ k) (ha : 3 ≤ a) (_hab : a < b)
    (hxa : 2 ^ a ≤ x) (hxb : x < 2 ^ b)
    (hC : fixedDyadicIntervalConstant42 k a b ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 := by
  let R : ℕ := 2 ^ k
  let l : ℝ := Real.log 2
  let L : ℝ := (k : ℝ) * l
  let D : ℝ := L ^ 2 / 3 + famC1 * L + famC0 - famCorr k
  let q : ℝ := D / L ^ 2
  have hllo : (0.6931471803 : ℝ) < l := Real.log_two_gt_d9
  have hlhi : l < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlpos : 0 < l := by linarith
  have hkposreal : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hLpos : 0 < L := by positivity
  have hLsqpos : 0 < L ^ 2 := pow_pos hLpos 2
  have hDpos : 0 < D := by
    dsimp [D, L, l]
    exact famD_pos k hk
  have hqpos : 0 < q := by positivity
  have hlogR : Real.log ((R : ℕ) : ℝ) = L := by
    dsimp [R, L]
    exact log_two_pow_nat k
  have hDbase0 := truncatedSelbergDenominator_ge_family_closed x R k le_rfl hk
  rw [hlogR] at hDbase0
  have hDbase : D ≤ truncatedSelbergDenominator (sgBoundingSieve x R) R := by
    exact hDbase0
  have hqmult : q * Real.log ((R : ℕ) : ℝ) ^ 2 = D := by
    rw [hlogR]
    dsimp [q]
    exact div_mul_cancel₀ D hLsqpos.ne'
  have hD0 : q * Real.log ((R : ℕ) : ℝ) ^ 2 ≤
      truncatedSelbergDenominator (sgBoundingSieve x R) R := by
    rw [hqmult]
    exact hDbase
  have hpack := piSG_le_of_denominator_bound_refined x R k (by omega) le_rfl hqpos hD0
  have hx1 : 1 < x := by
    have hpowge : 2 ≤ 2 ^ 3 := by simp
    have hmin : 2 ^ 3 ≤ x := (Nat.pow_le_pow_right (by norm_num : 0 < 2) ha).trans hxa
    exact lt_of_lt_of_le (by norm_num : 1 < 2) (hpowge.trans hmin)
  have hx0 : x ≠ 0 := by omega
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  have hxbreal : (x : ℝ) < ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hxb
  have hlogxlt : Real.log x < (b : ℝ) * l := by
    have hlt := Real.log_lt_log hxpos hxbreal
    have hpowcast : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by norm_num
    rw [hpowcast, Real.log_pow] at hlt
    exact hlt
  have hXnonneg : 0 ≤ Real.log x := le_of_lt hlogxpos
  have hbnonneg : 0 ≤ (b : ℝ) * l := by positivity
  have hXsq : (Real.log x) ^ 2 ≤ ((b : ℝ) * l) ^ 2 :=
    pow_le_pow_left₀ hXnonneg hlogxlt.le 2
  have h2apos : 0 < ((2 ^ a : ℕ) : ℝ) := by positivity
  have hxareal : ((2 ^ a : ℕ) : ℝ) ≤ x := by exact_mod_cast hxa
  let S : ℝ := (x : ℝ) / (Real.log x) ^ 2
  have hSpos : 0 < S := by
    dsimp [S]
    exact div_pos hxpos (pow_pos hlogxpos 2)
  have hrawpos : 0 ≤ ((((R ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) + ((R : ℕ) : ℝ) + 1) := by
    have hpoly : 0 ≤ sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) :=
      sgRemPoly6_nonneg (by positivity)
    positivity
  have hsmall : ((((R ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) + ((R : ℕ) : ℝ) + 1) ≤
      (((((R ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) + ((R : ℕ) : ℝ) + 1) *
        ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ)) * S := by
    dsimp [S]
    exact le_mul_scale_of_sq_le hrawpos hlogxpos h2apos hxareal hXsq
  have hmain : (1 / q) * (x : ℝ) /
        Real.log ((R : ℕ) : ℝ) ^ 2 ≤
      (((b : ℝ) * l) ^ 2 / D) * S := by
    rw [hlogR]
    have heqmain : (1 / q) * (x : ℝ) / L ^ 2 = (x : ℝ) / D := by
      dsimp [q]
      field_simp [hDpos.ne', hLsqpos.ne']
    rw [heqmain]
    dsimp [S]
    exact div_const_le_ratio_scale hxpos.le hlogxpos hDpos hXsq
  have hcomponents : (piSG x : ℝ) ≤
      ((((b : ℝ) * l) ^ 2 / D) +
        (((((R ^ 2 : ℕ) : ℝ)) *
          sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) + ((R : ℕ) : ℝ) + 1) *
          ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ))) * S := by
    have hsplit : ((R : ℕ) : ℝ) + 1 +
        ((((R ^ 2 : ℕ) : ℝ)) * sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ))) ≤
      (((((R ^ 2 : ℕ) : ℝ)) * sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) +
        ((R : ℕ) : ℝ) + 1) * ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ)) * S := by
      nlinarith
    nlinarith
  have hCshape : fixedDyadicIntervalConstant42 k a b =
      ((((b : ℝ) * l) ^ 2 / D) +
        (((((R ^ 2 : ℕ) : ℝ)) *
          sgRemPoly6 (2 * Real.log ((R : ℕ) : ℝ)) + ((R : ℕ) : ℝ) + 1) *
          ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ))) := by
    dsimp [fixedDyadicIntervalConstant42, R, L, D, l]
  have hfinal : (piSG x : ℝ) ≤ C * S := by
    rw [hCshape] at hC
    have hsc := mul_le_mul_of_nonneg_right hC hSpos.le
    exact hcomponents.trans hsc
  dsimp [S] at hfinal
  convert hfinal using 1; ring

/-- A rational-interval upper surrogate for the family-denominator fixed
interval constant.  Since `famC1` is positive, the denominator lower bound
uses the lower `log 2` decimal `lo` in the positive linear term, and the
correction is upper-bounded with the upper decimal `hi` and the upper cop6
bound `0.3088`. -/
noncomputable def fixedDyadicIntervalConstant42Upper
    (k a b : ℕ) (lo hi : ℝ) : ℝ :=
  ((b : ℝ) * hi) ^ 2 /
      (((k : ℝ) * lo) ^ 2 / 3 + 1.1322 * ((k : ℝ) * lo) + 0.678 -
        28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088)) +
    (((((2 ^ k) ^ 2 : ℕ) : ℝ) *
          sgRemPoly6 (2 * ((k : ℝ) * hi)) +
        ((2 ^ k : ℕ) : ℝ) + 1) *
      ((b : ℝ) * hi) ^ 2) /
      ((2 ^ a : ℕ) : ℝ)

/-- The surrogate bounds the true family constant from above. -/
theorem fixedConstant42_le_upper (k a b : ℕ) {lo hi : ℝ}
    (hk : 7 ≤ k)
    (hlo0 : 0 < lo) (hlo69 : (0.69 : ℝ) ≤ lo) (hhi70 : hi ≤ (0.70 : ℝ))
    (hlo : lo ≤ Real.log 2) (hhi : Real.log 2 ≤ hi) :
    fixedDyadicIntervalConstant42 k a b ≤
      fixedDyadicIntervalConstant42Upper k a b lo hi := by
  let l : ℝ := Real.log 2
  have hlpos : 0 < l := by linarith
  have hknonneg : 0 ≤ (k : ℝ) := by positivity
  have hbb_nonneg : 0 ≤ (b : ℝ) := by positivity
  have hbstep : (b : ℝ) * l ≤ (b : ℝ) * hi :=
    mul_le_mul_of_nonneg_left hhi hbb_nonneg
  have hblpos : 0 ≤ (b : ℝ) * l := by positivity
  have hb2 : ((b : ℝ) * l) ^ 2 ≤ ((b : ℝ) * hi) ^ 2 :=
    pow_le_pow_left₀ hblpos hbstep 2
  have hf1l := famC1_gt
  have hf0l := famC0_gt
  have hcopu := cop6lin_lt
  have hklo_step : (k : ℝ) * lo ≤ (k : ℝ) * l :=
    mul_le_mul_of_nonneg_left hlo hknonneg
  have hkhi_step : (k : ℝ) * l ≤ (k : ℝ) * hi :=
    mul_le_mul_of_nonneg_left hhi hknonneg
  have hksq : ((k : ℝ) * lo) ^ 2 ≤ ((k : ℝ) * l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hklo_step 2
  have hklononneg : 0 ≤ (k : ℝ) * lo := by positivity
  have hf1term : 1.1322 * ((k : ℝ) * lo) ≤ famC1 * ((k : ℝ) * l) := by
    have h1 : (1.1322 : ℝ) ≤ famC1 := le_of_lt hf1l
    have h2 : 1.1322 * ((k : ℝ) * lo) ≤ famC1 * ((k : ℝ) * lo) :=
      mul_le_mul_of_nonneg_right h1 hklononneg
    have h3 : famC1 * ((k : ℝ) * lo) ≤ famC1 * ((k : ℝ) * l) :=
      mul_le_mul_of_nonneg_left hklo_step (by linarith)
    exact h2.trans h3
  have hcorrle : famCorr k ≤ 28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088) := by
    unfold famCorr
    have hlogR : Real.log 2 ≤ hi := hhi
    have hfacle : (k : ℝ) * l / 9 + cop6lin ≤ ((k : ℝ) * hi) / 9 + 0.3088 := by
      linarith [hkhi_step]
    have hnn : 0 ≤ 28 * (1 / 2 : ℝ) ^ k := by positivity
    exact mul_le_mul_of_nonneg_left hfacle hnn
  have hDlower : ((k : ℝ) * lo) ^ 2 / 3 + 1.1322 * ((k : ℝ) * lo) + 0.678 -
        28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088) ≤
      ((k : ℝ) * l) ^ 2 / 3 + famC1 * ((k : ℝ) * l) + famC0 - famCorr k := by
    linarith [hksq, hf1term, hf0l, hcorrle]
  have hDlowerpos : 0 < ((k : ℝ) * lo) ^ 2 / 3 + 1.1322 * ((k : ℝ) * lo) + 0.678 -
      28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088) := by
    have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcorr : 28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088) ≤
        28 * (1 / 2) ^ 7 * (((k : ℝ) * hi) / 9 + 0.3088) := by
      have hhalf : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 7 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have hfacpos : 0 ≤ ((k : ℝ) * hi) / 9 + 0.3088 := by
        have hhipos : 0 < hi := by linarith [hlpos, hhi]
        positivity
      have hmul : (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088) ≤
          (1 / 2) ^ 7 * (((k : ℝ) * hi) / 9 + 0.3088) :=
        mul_le_mul_of_nonneg_right hhalf hfacpos
      have h28nn : (0 : ℝ) ≤ 28 := by norm_num
      calc 28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088)
          = 28 * ((1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088)) := by ring
        _ ≤ 28 * ((1 / 2 : ℝ) ^ 7 * (((k : ℝ) * hi) / 9 + 0.3088)) :=
          mul_le_mul_of_nonneg_left hmul h28nn
        _ = 28 * (1 / 2 : ℝ) ^ 7 * (((k : ℝ) * hi) / 9 + 0.3088) := by ring
    have hkhib : (k : ℝ) * hi ≤ (k : ℝ) * 0.70 :=
      mul_le_mul_of_nonneg_left hhi70 hknonneg
    have hklb : 7 * (0.69 : ℝ) ≤ (k : ℝ) * lo := by
      have h3 : (7 : ℝ) ≤ (k : ℝ) := hk7
      have h4 : (0:ℝ) ≤ 0.69 := by norm_num
      have h5 := mul_le_mul h3 hlo69 h4 hknonneg
      nlinarith [h5]
    have hklosq : (7 * (0.69 : ℝ)) ^ 2 ≤ ((k : ℝ) * lo) ^ 2 := by
      have h1 : (0:ℝ) ≤ 7 * 0.69 := by norm_num
      exact pow_le_pow_left₀ h1 hklb 2
    nlinarith [hcorr, hkhib, hklb, hklosq]
  have hmain : ((b : ℝ) * l) ^ 2 /
        (((k : ℝ) * l) ^ 2 / 3 + famC1 * ((k : ℝ) * l) + famC0 - famCorr k) ≤
      ((b : ℝ) * hi) ^ 2 /
        (((k : ℝ) * lo) ^ 2 / 3 + 1.1322 * ((k : ℝ) * lo) + 0.678 -
          28 * (1 / 2 : ℝ) ^ k * (((k : ℝ) * hi) / 9 + 0.3088)) := by
    have hDpos : 0 < ((k : ℝ) * l) ^ 2 / 3 + famC1 * ((k : ℝ) * l) + famC0 - famCorr k :=
      lt_of_lt_of_le hDlowerpos hDlower
    have h1 := div_le_div_of_nonneg_right hb2 hDpos.le
    have h2 := div_le_div_of_nonneg_left (sq_nonneg ((b : ℝ) * hi)) hDlowerpos hDlower
    exact h1.trans h2
  have hnumlo : (Real.log ((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * l := log_two_pow_nat k
  have hfacestep : 2 * Real.log ((2 ^ k : ℕ) : ℝ) ≤ 2 * ((k : ℝ) * hi) := by
    rw [hnumlo]
    linarith [hkhi_step]
  have hfacenonneg : 0 ≤ 2 * Real.log ((2 ^ k : ℕ) : ℝ) := by positivity
  have hface5 := sgRemPoly6_mono hfacenonneg hfacestep
  have hR2nonneg : 0 ≤ ((((2 ^ k) ^ 2 : ℕ) : ℝ)) := by positivity
  have h2apos : 0 < ((2 ^ a : ℕ) : ℝ) := by positivity
  have hfac1 : (((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) +
      ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * ((k : ℝ) * hi)) +
        ((2 ^ k : ℕ) : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_left hface5 hR2nonneg
    linarith [h]
  have hfac2 : ((((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) +
      ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * l) ^ 2 ≤
      ((((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * ((k : ℝ) * hi)) +
        ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * hi) ^ 2 := by
    have hfac1pos : 0 ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) +
        ((2 ^ k : ℕ) : ℝ) + 1 := by
      have hpoly : 0 ≤ sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) :=
        sgRemPoly6_nonneg (by positivity)
      positivity
    have hb2nn' : 0 ≤ ((b : ℝ) * l) ^ 2 := by positivity
    have hhipos : 0 < hi := by linarith [hlpos]
    have hBpos : 0 ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * ((k : ℝ) * hi)) +
        ((2 ^ k : ℕ) : ℝ) + 1 := by
      have hpoly : 0 ≤ sgRemPoly6 (2 * ((k : ℝ) * hi)) :=
        sgRemPoly6_nonneg (by positivity)
      positivity
    exact mul_le_mul hfac1 hb2 hb2nn' hBpos
  have herr : (((((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * Real.log ((2 ^ k : ℕ) : ℝ)) +
      ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * l) ^ 2) / ((2 ^ a : ℕ) : ℝ) ≤
      (((((2 ^ k) ^ 2 : ℕ) : ℝ) * sgRemPoly6 (2 * ((k : ℝ) * hi)) +
        ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * hi) ^ 2) / ((2 ^ a : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hfac2 h2apos.le
  unfold fixedDyadicIntervalConstant42 fixedDyadicIntervalConstant42Upper
  linarith [hmain, herr]

/-- A fixed-`k` dyadic interval bound with the family-denominator constant
checked numerically against the nine-digit bounds for `log 2`. -/
theorem piSG_le_of_interval_numeric_42 (x k a b : ℕ) {C : ℝ}
    (hk : 7 ≤ k) (ha : 3 ≤ a) (hab : a < b)
    (hxa : 2 ^ a ≤ x) (hxb : x < 2 ^ b)
    (hC : fixedDyadicIntervalConstant42Upper k a b
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 := by
  have hlo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hhi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hlo69 : (0.69 : ℝ) ≤ 6931471803 / 10000000000 := by norm_num
  have hhi70 : (6931471808 / 10000000000 : ℝ) ≤ 0.70 := by norm_num
  exact piSG_le_of_fixed_dyadic_interval_42 x k a b hk ha hab hxa hxb
    ((fixedConstant42_le_upper k a b hk (by norm_num) hlo69 hhi70 hlo hhi).trans hC)

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (7, 33, 34)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_7_33_34_le_46 :
    fixedDyadicIntervalConstant42Upper 7 33 34
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (7, 34, 35)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_7_34_35_le_46 :
    fixedDyadicIntervalConstant42Upper 7 34 35
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (8, 35, 36)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_8_35_36_le_46 :
    fixedDyadicIntervalConstant42Upper 8 35 36
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (8, 36, 37)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_8_36_37_le_46 :
    fixedDyadicIntervalConstant42Upper 8 36 37
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (8, 37, 38)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_8_37_38_le_46 :
    fixedDyadicIntervalConstant42Upper 8 37 38
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (8, 38, 39)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_8_38_39_le_46 :
    fixedDyadicIntervalConstant42Upper 8 38 39
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (9, 39, 41)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_9_39_41_le_46 :
    fixedDyadicIntervalConstant42Upper 9 39 41
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (9, 41, 43)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_9_41_43_le_46 :
    fixedDyadicIntervalConstant42Upper 9 41 43
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (10, 43, 46)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_10_43_46_le_46 :
    fixedDyadicIntervalConstant42Upper 10 43 46
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (11, 46, 50)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_11_46_50_le_46 :
    fixedDyadicIntervalConstant42Upper 11 46 50
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (13, 50, 56)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_13_50_56_le_46 :
    fixedDyadicIntervalConstant42Upper 13 50 56
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (15, 56, 65)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_15_56_65_le_46 :
    fixedDyadicIntervalConstant42Upper 15 56 65
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (18, 65, 78)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_18_65_78_le_46 :
    fixedDyadicIntervalConstant42Upper 18 65 78
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

/-- Numeric instance: the family-denominator constant for `(k, a, b) = (24, 78, 99)`,
target numeral 46 (Brief 42 cover). -/
theorem fixedIntervalConst42_24_78_99_le_46 :
    fixedDyadicIntervalConstant42Upper 24 78 99
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (46 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant42Upper, sgRemPoly6]

end PsiQ2
