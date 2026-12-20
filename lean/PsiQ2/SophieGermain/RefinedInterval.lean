import PsiQ2.SophieGermain.DenominatorRefined
import PsiQ2.SophieGermain.ThresholdBounds
import Mathlib.Tactic

/-!
Fixed-dyadic-interval packaging using the refined denominator lower bound
`L^2/3 + f1·L + f0 − 4/2^k` with leading coefficient `1/3`, built in
`SophieGermain/DenominatorRefined.lean`.  The structure mirrors the clean
packaging of `SophieGermain/ThresholdBounds.lean` with the stronger
denominator input.  These are upper bounds only.
-/

namespace PsiQ2

/-- Lower decimal bound on the strip-2 constant. -/
theorem strip2f0_gt : (2.8400 : ℝ) < strip2f0 := by
  have hg0l := strip3g0_gt
  have hf1l := strip2f1_gt
  have hf1u := strip2f1_lt
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h2pos : 0 < Real.log 2 := by linarith
  unfold strip2f0
  have hsq : (0.6931471803 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.6931471803) (le_of_lt h2g) 2
    simpa using h
  have hprod : (0.2148 : ℝ) * 0.6931471803 ≤ -strip2f1 * Real.log 2 := by
    have hf1neg : 0 ≤ -strip2f1 := by linarith
    have h1 : (0.2148 : ℝ) ≤ -strip2f1 := by linarith
    have h2nn : 0 ≤ Real.log 2 := le_of_lt h2pos
    exact mul_le_mul h1 (le_of_lt h2g) (by norm_num) hf1neg
  nlinarith [hsq, hprod]

/-- Positivity of the refined dyadic denominator closed form. -/
theorem strip2D_pos (k : ℕ) (hk : 2 ≤ k) :
    (0 : ℝ) < ((k : ℝ) * Real.log 2) ^ 2 / 3 + strip2f1 * ((k : ℝ) * Real.log 2) +
      strip2f0 - 4 * (1 / 2 : ℝ) ^ k := by
  have hf1l := strip2f1_gt
  have hf0l := strip2f0_gt
  have h2g := Real.log_two_gt_d9
  have h2pos : 0 < Real.log 2 := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hLpos : 0 < (k : ℝ) * Real.log 2 := by positivity
  have hLge : (1.3862943606 : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [h2g]
  have hcorr : 4 * (1 / 2 : ℝ) ^ k ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    norm_num at h1 ⊢
    linarith
  have hsq : ((k : ℝ) * Real.log 2) ^ 2 / 3 ≥ ((k : ℝ) * Real.log 2) * (1.3862943606 / 3) := by
    have h1 : ((k : ℝ) * Real.log 2) ^ 2 = ((k : ℝ) * Real.log 2) * ((k : ℝ) * Real.log 2) := by ring
    rw [h1]
    have h2 : (0:ℝ) ≤ (k : ℝ) * Real.log 2 := le_of_lt hLpos
    have h3 := mul_le_mul_of_nonneg_left hLge h2
    nlinarith
  nlinarith [hsq]

/-- The fixed-dyadic-interval constant using the refined denominator bound. -/
noncomputable def fixedDyadicIntervalConstantRefined (k a b : ℕ) : ℝ :=
  ((b : ℝ) * Real.log 2) ^ 2 /
      (((k : ℝ) * Real.log 2) ^ 2 / 3 + strip2f1 * ((k : ℝ) * Real.log 2) + strip2f0 -
        4 * (1 / 2 : ℝ) ^ k) +
    (((((2 ^ k) ^ 2 : ℕ) : ℝ) *
          (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1) *
      ((b : ℝ) * Real.log 2) ^ 2) /
      ((2 ^ a : ℕ) : ℝ)

/-- The fixed-dyadic-interval packaging theorem with the refined denominator
bound. -/
theorem piSG_le_of_fixed_dyadic_interval_refined
    (x k a b : ℕ) {C : ℝ}
    (hk : 2 ≤ k) (ha : 3 ≤ a) (_hab : a < b)
    (hxa : 2 ^ a ≤ x) (hxb : x < 2 ^ b)
    (hC : fixedDyadicIntervalConstantRefined k a b ≤ C) :
    (piSG x : ℝ) ≤ C * (x : ℝ) / (Real.log x) ^ 2 := by
  let R : ℕ := 2 ^ k
  let l : ℝ := Real.log 2
  let L : ℝ := (k : ℝ) * l
  let D : ℝ := L ^ 2 / 3 + strip2f1 * L + strip2f0 - 4 * (1 / 2 : ℝ) ^ k
  let q : ℝ := D / L ^ 2
  have hllo : (0.6931471803 : ℝ) < l := Real.log_two_gt_d9
  have hlhi : l < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlpos : 0 < l := by linarith
  have hkposreal : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hLpos : 0 < L := by positivity
  have hLsqpos : 0 < L ^ 2 := pow_pos hLpos 2
  have hDpos : 0 < D := by
    dsimp [D, L, l]
    exact strip2D_pos k hk
  have hqpos : 0 < q := by positivity
  have hlogR : Real.log ((R : ℕ) : ℝ) = L := by
    dsimp [R, L]
    exact log_two_pow_nat k
  have hDbase0 := truncatedSelbergDenominator_ge_refined x R k le_rfl hk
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
  have hpack := piSG_le_of_denominator_bound x R k (by omega) le_rfl hqpos hD0
  have hx1 : 1 < x := by
    have hpowge0 : 2 ^ 1 ≤ 2 ^ 3 :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ 3)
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
        (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5 + ((R : ℕ) : ℝ) + 1) := by positivity
  have hsmall : ((((R ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5 + ((R : ℕ) : ℝ) + 1) ≤
      (((((R ^ 2 : ℕ) : ℝ)) *
        (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5 + ((R : ℕ) : ℝ) + 1) *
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
          (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5 + ((R : ℕ) : ℝ) + 1) *
          ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ))) * S := by
    have hsplit : ((R : ℕ) : ℝ) + 1 +
        ((((R ^ 2 : ℕ) : ℝ)) * (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5) ≤
      (((((R ^ 2 : ℕ) : ℝ)) * (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5 +
        ((R : ℕ) : ℝ) + 1) * ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ)) * S := by
      nlinarith
    nlinarith
  have hCshape : fixedDyadicIntervalConstantRefined k a b =
      ((((b : ℝ) * l) ^ 2 / D) +
        (((((R ^ 2 : ℕ) : ℝ)) *
          (2 * Real.log ((R : ℕ) : ℝ) + 1) ^ 5 + ((R : ℕ) : ℝ) + 1) *
          ((b : ℝ) * l) ^ 2 / ((2 ^ a : ℕ) : ℝ))) := by
    dsimp [fixedDyadicIntervalConstantRefined, R, L, D, l]
  have hfinal : (piSG x : ℝ) ≤ C * S := by
    rw [hCshape] at hC
    have hsc := mul_le_mul_of_nonneg_right hC hSpos.le
    exact hcomponents.trans hsc
  dsimp [S] at hfinal
  convert hfinal using 1; ring

/-- A rational-interval upper surrogate for the refined fixed-interval constant. -/
noncomputable def fixedDyadicIntervalConstantRefinedUpper
    (k a b : ℕ) (lo hi : ℝ) : ℝ :=
  ((b : ℝ) * hi) ^ 2 /
      (((k : ℝ) * lo) ^ 2 / 3 + (-0.2160) * ((k : ℝ) * hi) + 2.8400 -
        4 * (1 / 2 : ℝ) ^ k) +
    (((((2 ^ k) ^ 2 : ℕ) : ℝ) *
          (2 * ((k : ℝ) * hi) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1) *
      ((b : ℝ) * hi) ^ 2) /
      ((2 ^ a : ℕ) : ℝ)

/-- The surrogate bounds the true refined constant from above. -/
theorem fixedConstantRefined_le_upper (k a b : ℕ) {lo hi : ℝ}
    (hk : 2 ≤ k)
    (hlo0 : 0 < lo) (hlo69 : (0.69 : ℝ) ≤ lo) (hhi70 : hi ≤ (0.70 : ℝ))
    (hlo : lo ≤ Real.log 2) (hhi : Real.log 2 ≤ hi) :
    fixedDyadicIntervalConstantRefined k a b ≤
      fixedDyadicIntervalConstantRefinedUpper k a b lo hi := by
  let l : ℝ := Real.log 2
  have hlpos : 0 < l := by linarith
  have hknonneg : 0 ≤ (k : ℝ) := by positivity
  have hbb_nonneg : 0 ≤ (b : ℝ) := by positivity
  have hbstep : (b : ℝ) * l ≤ (b : ℝ) * hi :=
    mul_le_mul_of_nonneg_left hhi hbb_nonneg
  have hblpos : 0 ≤ (b : ℝ) * l := by positivity
  have hb2 : ((b : ℝ) * l) ^ 2 ≤ ((b : ℝ) * hi) ^ 2 :=
    pow_le_pow_left₀ hblpos hbstep 2
  have hf1l := strip2f1_gt
  have hf0l := strip2f0_gt
  have hklo_step : (k : ℝ) * lo ≤ (k : ℝ) * l :=
    mul_le_mul_of_nonneg_left hlo hknonneg
  have hkhi_step : (k : ℝ) * l ≤ (k : ℝ) * hi :=
    mul_le_mul_of_nonneg_left hhi hknonneg
  have hksq : ((k : ℝ) * lo) ^ 2 ≤ ((k : ℝ) * l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hklo_step 2
  have hklnn : 0 ≤ (k : ℝ) * l := by positivity
  have hf1term : (-0.2160) * ((k : ℝ) * hi) ≤ strip2f1 * ((k : ℝ) * l) := by
    have hf1u := strip2f1_lt
    have h1 : -strip2f1 ≤ 0.2160 := by linarith
    have h2 : strip2f1 * ((k : ℝ) * l) = -(-strip2f1) * ((k : ℝ) * l) := by ring
    rw [h2]
    have h3 : (-strip2f1) * ((k : ℝ) * l) ≤ (0.2160 : ℝ) * ((k : ℝ) * hi) :=
      mul_le_mul h1 hkhi_step hklnn (by norm_num)
    linarith
  have hcorrle : 4 * (1 / 2 : ℝ) ^ k ≤ 4 * (1 / 2 : ℝ) ^ k := le_rfl
  have hDlower : ((k : ℝ) * lo) ^ 2 / 3 + (-0.2160) * ((k : ℝ) * hi) + 2.8400 -
        4 * (1 / 2 : ℝ) ^ k ≤
      ((k : ℝ) * l) ^ 2 / 3 + strip2f1 * ((k : ℝ) * l) + strip2f0 - 4 * (1 / 2 : ℝ) ^ k := by
    linarith [hksq, hf1term]
  have hDlowerpos : 0 < ((k : ℝ) * lo) ^ 2 / 3 + (-0.2160) * ((k : ℝ) * hi) + 2.8400 -
      4 * (1 / 2 : ℝ) ^ k := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcorr : 4 * (1 / 2 : ℝ) ^ k ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      norm_num at h1 ⊢
      linarith
    have hkhge : (k : ℝ) * lo ≤ (k : ℝ) * hi :=
      mul_le_mul_of_nonneg_left (hlo.trans hhi) hknonneg
    have hklosqpos : 0 ≤ ((k : ℝ) * lo) ^ 2 := by positivity
    have hklopos : 0 < (k : ℝ) * lo := by positivity
    -- the quadratic-in-klo dominates: for k*lo >= 2*0.69 = 1.38 the square term beats the linear loss
    have hklb : (1.38 : ℝ) ≤ (k : ℝ) * lo := by
      have h1 : (0.69 : ℝ) * 2 ≤ (k : ℝ) * lo := by
        have h2 : (0.69 : ℝ) ≤ lo := hlo69
        have h3 : (2 : ℝ) ≤ (k : ℝ) := hk2
        have h4 : (0:ℝ) ≤ 0.69 := by norm_num
        have h5 := mul_le_mul h3 h2 h4 hknonneg
        nlinarith [h5]
      nlinarith [h1]
    have hkhib : (k : ℝ) * hi ≤ (k : ℝ) * 0.70 :=
      mul_le_mul_of_nonneg_left hhi70 hknonneg
    -- (k lo)^2/3 >= (1.38/3)*(k lo) >= 0.46*0.69*k = 0.3174k and 0.216*(k hi) <= 0.1512*k
    have hsqb : ((k : ℝ) * lo) ^ 2 / 3 ≥ (1.38 / 3 : ℝ) * ((k : ℝ) * lo) := by
      have h1 : ((k : ℝ) * lo) ^ 2 = ((k : ℝ) * lo) * ((k : ℝ) * lo) := by ring
      rw [h1]
      have h2 : (0:ℝ) ≤ (k : ℝ) * lo := le_of_lt hklopos
      have h3 := mul_le_mul_of_nonneg_left hklb h2
      nlinarith [h3]
    have hklolb : (0.69 : ℝ) * (k : ℝ) ≤ (k : ℝ) * lo := by
      have h := mul_le_mul_of_nonneg_left hlo69 hknonneg
      nlinarith [h]
    nlinarith [hsqb, hkhib, hklolb]
  have hmain : ((b : ℝ) * l) ^ 2 /
        (((k : ℝ) * l) ^ 2 / 3 + strip2f1 * ((k : ℝ) * l) + strip2f0 - 4 * (1 / 2 : ℝ) ^ k) ≤
      ((b : ℝ) * hi) ^ 2 /
        (((k : ℝ) * lo) ^ 2 / 3 + (-0.2160) * ((k : ℝ) * hi) + 2.8400 - 4 * (1 / 2 : ℝ) ^ k) := by
    have hDpos : 0 < ((k : ℝ) * l) ^ 2 / 3 + strip2f1 * ((k : ℝ) * l) + strip2f0 -
        4 * (1 / 2 : ℝ) ^ k :=
      lt_of_lt_of_le hDlowerpos hDlower
    have h1 := div_le_div_of_nonneg_right hb2 hDpos.le
    have h2 := div_le_div_of_nonneg_left (sq_nonneg ((b : ℝ) * hi)) hDlowerpos hDlower
    exact h1.trans h2
  have hnumlo : (Real.log ((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * l := log_two_pow_nat k
  have hfacestep : 2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) * hi) + 1 := by
    rw [hnumlo]
    linarith [hkhi_step]
  have hfacenonneg : 0 ≤ 2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1 := by positivity
  have hface5 : (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 ≤
      (2 * ((k : ℝ) * hi) + 1) ^ 5 :=
    pow_le_pow_left₀ hfacenonneg hfacestep 5
  have hR2nonneg : 0 ≤ ((((2 ^ k) ^ 2 : ℕ) : ℝ)) := by positivity
  have h2apos : 0 < ((2 ^ a : ℕ) : ℝ) := by positivity
  have hfac1 : (((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 +
      ((2 ^ k : ℕ) : ℝ) + 1 ≤
      (((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * ((k : ℝ) * hi) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_left hface5 hR2nonneg
    linarith [h]
  have hfac2 : ((((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 +
      ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * l) ^ 2 ≤
      ((((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * ((k : ℝ) * hi) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * hi) ^ 2 := by
    have hfac1pos : 0 ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1 := by positivity
    have hb2nn' : 0 ≤ ((b : ℝ) * l) ^ 2 := by positivity
    have hhipos : 0 < hi := by linarith [hlpos]
    have hBpos : 0 ≤ (((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * ((k : ℝ) * hi) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1 := by
      have h1 : 0 ≤ 2 * ((k : ℝ) * hi) + 1 := by positivity
      positivity
    exact mul_le_mul hfac1 hb2 hb2nn' hBpos
  have herr : (((((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 +
      ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * l) ^ 2) / ((2 ^ a : ℕ) : ℝ) ≤
      (((((2 ^ k) ^ 2 : ℕ) : ℝ) * (2 * ((k : ℝ) * hi) + 1) ^ 5 +
        ((2 ^ k : ℕ) : ℝ) + 1) * ((b : ℝ) * hi) ^ 2) / ((2 ^ a : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hfac2 h2apos.le
  unfold fixedDyadicIntervalConstantRefined fixedDyadicIntervalConstantRefinedUpper
  linarith [hmain, herr]


/-- A fixed-`k` dyadic interval bound with the refined constant checked
numerically against the nine-digit bounds for `log 2`. -/
theorem piSG_le_of_interval_numeric_refined (x k a b : ℕ) {C : ℝ}
    (hk : 2 ≤ k) (ha : 3 ≤ a) (hab : a < b)
    (hxa : 2 ^ a ≤ x) (hxb : x < 2 ^ b)
    (hC : fixedDyadicIntervalConstantRefinedUpper k a b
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
  exact piSG_le_of_fixed_dyadic_interval_refined x k a b hk ha hab hxa hxb
    ((fixedConstantRefined_le_upper k a b hk (by norm_num) hlo69 hhi70 hlo hhi).trans hC)


/-- Numeric instance: the refined constant for `(k, a, b) = (7, 38, 39)`. -/
theorem fixedIntervalRefinedConst_7_38_39_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 7 38 39
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (7, 39, 40)`. -/
theorem fixedIntervalRefinedConst_7_39_40_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 7 39 40
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (8, 40, 41)`. -/
theorem fixedIntervalRefinedConst_8_40_41_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 8 40 41
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (8, 41, 43)`. -/
theorem fixedIntervalRefinedConst_8_41_43_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 8 41 43
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (9, 43, 45)`. -/
theorem fixedIntervalRefinedConst_9_43_45_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 9 43 45
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (9, 45, 48)`. -/
theorem fixedIntervalRefinedConst_9_45_48_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 9 45 48
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (10, 48, 53)`. -/
theorem fixedIntervalRefinedConst_10_48_53_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 10 48 53
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (12, 53, 62)`. -/
theorem fixedIntervalRefinedConst_12_53_62_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 12 53 62
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (15, 62, 78)`. -/
theorem fixedIntervalRefinedConst_15_62_78_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 15 62 78
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (19, 78, 99)`. -/
theorem fixedIntervalRefinedConst_19_78_99_le_84 :
    fixedDyadicIntervalConstantRefinedUpper 19 78 99
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (84 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (30, 99, 106)`. -/
theorem fixedIntervalRefinedConst_30_99_106_le_40 :
    fixedDyadicIntervalConstantRefinedUpper 30 99 106
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (40 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (33, 106, 117)`. -/
theorem fixedIntervalRefinedConst_33_106_117_le_40 :
    fixedDyadicIntervalConstantRefinedUpper 33 106 117
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (40 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (38, 117, 134)`. -/
theorem fixedIntervalRefinedConst_38_117_134_le_40 :
    fixedDyadicIntervalConstantRefinedUpper 38 117 134
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (40 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

/-- Numeric instance: the refined constant for `(k, a, b) = (45, 134, 160)`. -/
theorem fixedIntervalRefinedConst_45_134_160_le_40 :
    fixedDyadicIntervalConstantRefinedUpper 45 134 160
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (40 : ℝ) := by
  norm_num [fixedDyadicIntervalConstantRefinedUpper]

end PsiQ2


