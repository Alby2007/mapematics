import PsiQ2.SophieGermain.Hyperbola
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Sharper elementary denominator bounds

This file sharpens the finite harmonic and divisor-sum estimates behind the
Sophie Germain Selberg denominator.  The first step is a two-sided expansion
of the odd harmonic sum with the correct leading coefficient `1/2`.
-/

noncomputable section

open Nat hiding log
open Finset Real

namespace PsiQ2

/-- The sum of reciprocals of the first `m` odd positive integers, written in
terms of ordinary harmonic numbers (over the rationals). -/
theorem sum_range_inv_two_mul_add_one_eq_harmonic_sub_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 : ℚ) / (2 * j + 1 : ℕ)) =
      harmonic (2 * m) - (1 / 2 : ℚ) * harmonic m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have htwo : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [htwo, harmonic_succ, harmonic_succ]
      have hm : harmonic (m + 1) = harmonic m + ((m + 1 : ℕ) : ℚ)⁻¹ :=
        harmonic_succ m
      rw [hm]
      have hmpos : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcast : ((2 * m + 2 : ℕ) : ℚ) = 2 * ((m + 1 : ℕ) : ℚ) := by
        have hn : (2 * m + 2 : ℕ) = 2 * (m + 1) := by ring
        rw [hn]
        norm_num
      have hcancel : (((2 * m + 1) + 1 : ℕ) : ℚ)⁻¹ -
          (1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹ = 0 := by
        have hs : ((2 * m + 1) + 1 : ℕ) = 2 * m + 2 := by ring
        rw [hs, hcast]
        field_simp [hmpos]
        ring
      rw [show harmonic (2 * m) + ((2 * m + 1 : ℕ) : ℚ)⁻¹ +
              (((2 * m + 1) + 1 : ℕ) : ℚ)⁻¹ -
            (1 / 2 : ℚ) * (harmonic m + ((m + 1 : ℕ) : ℚ)⁻¹) =
          harmonic (2 * m) - (1 / 2 : ℚ) * harmonic m +
            (((2 * m + 1 : ℕ) : ℚ)⁻¹ +
             ((((2 * m + 1) + 1 : ℕ) : ℚ)⁻¹ -
              (1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹)) by ring]
      rw [hcancel]
      ring

/-- The same harmonic expansion, after casting to the reals. -/
theorem sum_range_inv_two_mul_add_one_eq_harmonic_sub (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) =
      (harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * harmonic m := by
  have hq := sum_range_inv_two_mul_add_one_eq_harmonic_sub_rat m
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) hq
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hcast
  convert hcast using 1

/-- Exact harmonic expansion of the odd reciprocal sum. -/
theorem sum_inv_odd_eq_harmonic_sub (N : ℕ) :
    (∑ a ∈ sgOddUpto N, (1 : ℝ) / a) =
      (harmonic (2 * ((N + 1) / 2)) : ℝ) -
        (1 / 2 : ℝ) * harmonic ((N + 1) / 2) := by
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  · exact sum_range_inv_two_mul_add_one_eq_harmonic_sub ((N + 1) / 2)
  · intro a ha b hb hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega

/-- Upper harmonic estimate from the strict increasing Euler--Mascheroni
sequence. -/
theorem harmonic_lt_eulerMascheroni_add_log_succ (n : ℕ) :
    (harmonic n : ℝ) < Real.eulerMascheroniConstant + Real.log (n + 1) := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  simp [Real.eulerMascheroniSeq] at h
  linarith

/-- Lower harmonic estimate from the strict decreasing Euler--Mascheroni
sequence. -/
theorem eulerMascheroni_add_log_le_harmonic {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant + Real.log n < (harmonic n : ℝ) := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  simp [Real.eulerMascheroniSeq', hn0] at h
  linarith

/-- Uniform lower bound for the odd reciprocal sum, with the correct leading
coefficient.  The constant `9/16` is slightly weaker than the asymptotic
constant but is strong enough for the divisor-sum argument below. -/
theorem half_log_add_nine_sixteenth_le_sum_inv_odd {N : ℕ} (hN : 32 ≤ N) :
    (1 / 2 : ℝ) * Real.log N + (9 / 16 : ℝ) ≤
      ∑ a ∈ sgOddUpto N, (1 : ℝ) / a := by
  set m : ℕ := (N + 1) / 2 with hm
  have hm16 : 16 ≤ m := by
    rw [hm]
    omega
  have hmpos_nat : 1 ≤ m := le_trans (by norm_num : 1 ≤ 16) hm16
  have hmpos : 0 < (m : ℝ) := by positivity
  have hNpos : 0 < (N : ℝ) := by positivity
  have hNle2m_nat : N ≤ 2 * m := by
    rw [hm]
    omega
  have hNle2m : (N : ℝ) ≤ 2 * m := by exact_mod_cast hNle2m_nat
  rw [sum_inv_odd_eq_harmonic_sub]
  change (1 / 2 : ℝ) * Real.log N + (9 / 16 : ℝ) ≤
    (harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * harmonic m
  have hH2lo : Real.eulerMascheroniConstant + Real.log (2 * m : ℕ) <
      (harmonic (2 * m) : ℝ) := by
    apply eulerMascheroni_add_log_le_harmonic
    omega
  have hHmhi : (harmonic m : ℝ) <
      Real.eulerMascheroniConstant + Real.log ((m : ℝ) + 1) :=
    harmonic_lt_eulerMascheroni_add_log_succ m
  have hmain0 : (1 / 2 : ℝ) * Real.eulerMascheroniConstant +
        Real.log (2 * m : ℕ) - (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1) <
      (harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * harmonic m := by
    linarith
  have hlog2m : Real.log (2 * m : ℕ) = Real.log 2 + Real.log m := by
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by norm_num
    rw [hcast, Real.log_mul (by positivity) hmpos.ne']
  have hm1ratio : (m : ℝ) + 1 ≤ (17 / 16 : ℝ) * m := by
    have hm16r : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    linarith
  have hlogm1 : Real.log ((m : ℝ) + 1) ≤
      Real.log (17 / 16 : ℝ) + Real.log m := by
    calc
      Real.log ((m : ℝ) + 1) ≤ Real.log ((17 / 16 : ℝ) * m) := by
        apply Real.log_le_log
        · positivity
        · exact hm1ratio
      _ = Real.log (17 / 16 : ℝ) + Real.log m := by
        rw [Real.log_mul (by positivity) hmpos.ne']
  have hlogNm : Real.log N ≤ Real.log 2 + Real.log m := by
    calc
      Real.log N ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log hNpos hNle2m
      _ = Real.log 2 + Real.log m := by
        rw [Real.log_mul (by positivity) hmpos.ne']
  have hratio_hi : Real.log (17 / 16 : ℝ) ≤ 1 / 16 := by
    calc
      Real.log (17 / 16 : ℝ) ≤ (17 / 16 : ℝ) - 1 := by
        apply Real.log_le_sub_one_of_pos
        norm_num
      _ = 1 / 16 := by norm_num
  have hlog2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hgamma : (1 / 2 : ℝ) < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hnum : (1 / 2 : ℝ) * Real.log N + (9 / 16 : ℝ) ≤
      (1 / 2 : ℝ) * Real.eulerMascheroniConstant +
        Real.log (2 * m : ℕ) - (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1) := by
    rw [hlog2m]
    linarith
  exact hnum.trans hmain0.le


/-- Uniform upper bound for the odd reciprocal sum.  The additive constant
`3/4` is crude but sufficient for the weighted divisor estimate below. -/
theorem sum_inv_odd_le_half_log_add_three_quarters {N : ℕ} (hN : 32 ≤ N) :
    (∑ a ∈ sgOddUpto N, (1 : ℝ) / a) ≤
      (1 / 2 : ℝ) * Real.log N + (3 / 4 : ℝ) := by
  set m : ℕ := (N + 1) / 2 with hm
  have hm16 : 16 ≤ m := by
    rw [hm]
    omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hNpos : 0 < (N : ℝ) := by positivity
  have hNle2m_nat : N ≤ 2 * m := by
    rw [hm]
    omega
  have hNle2m : (N : ℝ) ≤ 2 * m := by exact_mod_cast hNle2m_nat
  have h2mleN1_nat : 2 * m ≤ N + 1 := by
    rw [hm]
    omega
  have h2mleN1 : 2 * (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h2mleN1_nat
  rw [sum_inv_odd_eq_harmonic_sub]
  change (harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * harmonic m ≤
    (1 / 2 : ℝ) * Real.log N + (3 / 4 : ℝ)
  have hH2hi : (harmonic (2 * m) : ℝ) <
      Real.eulerMascheroniConstant + Real.log ((2 * m : ℝ) + 1) := by
    simpa using harmonic_lt_eulerMascheroni_add_log_succ (2 * m)
  have hHmlo : Real.eulerMascheroniConstant + Real.log m <
      (harmonic m : ℝ) := by
    apply eulerMascheroni_add_log_le_harmonic
    omega
  have hmain0 : (harmonic (2 * m) : ℝ) - (1 / 2 : ℝ) * harmonic m <
      (1 / 2 : ℝ) * Real.eulerMascheroniConstant +
        Real.log ((2 * m : ℝ) + 1) - (1 / 2 : ℝ) * Real.log m := by
    linarith
  have hfactor : (2 * (m : ℝ) + 1) = (m : ℝ) * (2 + 1 / (m : ℝ)) := by
    field_simp [hmpos.ne']
  have hlog2m1 : Real.log ((2 * m : ℝ) + 1) =
      Real.log m + Real.log (2 + 1 / (m : ℝ)) := by
    rw [hfactor, Real.log_mul hmpos.ne' (by positivity)]
  have htwompos : 0 < 2 * (m : ℝ) := by positivity
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ Real.log ((N : ℝ) + 1) := by
    apply Real.log_le_log htwompos h2mleN1
  have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log m := by
    rw [Real.log_mul (by positivity) hmpos.ne']
  have hNfactor : (N : ℝ) + 1 = (N : ℝ) * (1 + 1 / (N : ℝ)) := by
    field_simp [hNpos.ne']
  have hlogN1 : Real.log ((N : ℝ) + 1) =
      Real.log N + Real.log (1 + 1 / (N : ℝ)) := by
    rw [hNfactor, Real.log_mul hNpos.ne' (by positivity)]
  have hlogm_upper : Real.log m ≤
      Real.log N - Real.log 2 + Real.log (1 + 1 / (N : ℝ)) := by
    linarith
  have hlogtwo_factor : Real.log (2 + 1 / (m : ℝ)) =
      Real.log 2 + Real.log (1 + 1 / (2 * (m : ℝ))) := by
    have hfac : (2 + 1 / (m : ℝ)) = 2 * (1 + 1 / (2 * (m : ℝ))) := by
      field_simp [hmpos.ne']
    rw [hfac, Real.log_mul (by positivity) (by positivity)]
  have hinv_le : 1 / (2 * (m : ℝ)) ≤ 1 / (N : ℝ) := by
    apply one_div_le_one_div_of_le hNpos hNle2m
  have hcorr1 : Real.log (1 + 1 / (2 * (m : ℝ))) ≤ 1 / (N : ℝ) := by
    calc
      Real.log (1 + 1 / (2 * (m : ℝ))) ≤ 1 / (2 * (m : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * (m : ℝ)) by positivity)
        linarith
      _ ≤ 1 / (N : ℝ) := hinv_le
  have hcorr2 : (1 / 2 : ℝ) * Real.log (1 + 1 / (N : ℝ)) ≤
      (1 / 2 : ℝ) * (1 / (N : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (N : ℝ) by positivity)
    linarith
  have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hinvN : 1 / (N : ℝ) ≤ 1 / 32 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hN32
  have hgamma : Real.eulerMascheroniConstant < 2 / 3 :=
    Real.eulerMascheroniConstant_lt_two_thirds
  have hlog2hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hupper0 : (1 / 2 : ℝ) * Real.eulerMascheroniConstant +
        Real.log ((2 * m : ℝ) + 1) - (1 / 2 : ℝ) * Real.log m ≤
      (1 / 2 : ℝ) * Real.log N + (3 / 4 : ℝ) := by
    rw [hlog2m1, hlogtwo_factor]
    linarith
  exact hmain0.le.trans hupper0


noncomputable def logDivSuccSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)

lemma logDivSuccSum_succ (N : ℕ) :
    logDivSuccSum (N + 1) = logDivSuccSum N +
      Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  simp [logDivSuccSum, Finset.sum_range_succ]

lemma log_div_two_mul_succ_cancel (m : ℕ) :
    Real.log ((2 * (m + 1) : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ) -
        (1 / 2 : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
        (1 / 2 : ℝ) * Real.log 2 / ((m + 1 : ℕ) : ℝ) = 0 := by
  set q : ℝ := ((m + 1 : ℕ) : ℝ)
  have hqpos : 0 < q := by positivity
  have hcast : ((2 * (m + 1) : ℕ) : ℝ) = 2 * q := by
    dsimp [q]
    norm_num
  rw [hcast]
  have hlog : Real.log (2 * q) = Real.log 2 + Real.log q := by
    rw [Real.log_mul (by positivity) hqpos.ne']
  rw [hlog]
  have hqcast : Real.log q = Real.log ((m + 1 : ℕ) : ℝ) := rfl
  rw [hqcast]
  field_simp [hqpos.ne']
  ring

theorem sum_range_log_div_two_mul_add_one_eq_weighted_sub (m : ℕ) :
    (∑ j ∈ Finset.range m,
      Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) =
      logDivSuccSum (2 * m) - (1 / 2 : ℝ) * logDivSuccSum m -
        (1 / 2 : ℝ) * Real.log 2 * (harmonic m : ℝ) := by
  induction m with
  | zero => simp [logDivSuccSum]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have htwo : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [htwo]
      rw [logDivSuccSum_succ, logDivSuccSum_succ]
      rw [logDivSuccSum_succ m]
      have hm : harmonic (m + 1) = harmonic m + ((m + 1 : ℕ) : ℚ)⁻¹ :=
        harmonic_succ m
      have hmreal : (harmonic (m + 1) : ℝ) =
          (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hm]
        norm_num
      rw [hmreal]
      have hcancel := log_div_two_mul_succ_cancel m
      ring_nf at hcancel ⊢
      linarith


theorem logDivSuccSum_eq_sum_Icc (N : ℕ) :
    logDivSuccSum N =
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) := by
  rw [logDivSuccSum, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun i : ℕ => Real.log (i : ℝ) / (i : ℝ)) 0 N (c := 1)]
  simp only [Finset.Ico_add_one_right_eq_Icc]

theorem integral_four_log_div_le_tail (N : ℕ) (hN : 4 ≤ N) :
    ∫ x in (4 : ℝ)..((N + 1 : ℕ) : ℝ), Real.log x / x ≤
      ∑ n ∈ Finset.Ico 4 (N + 1), Real.log (n : ℝ) / (n : ℝ) := by
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x)
      (Set.Icc (4 : ℝ) ((N + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    apply Real.log_div_self_antitoneOn
    · exact Real.exp_one_lt_three.le.trans (by linarith [hx.1] : (3:ℝ) ≤ x)
    · exact Real.exp_one_lt_three.le.trans (by linarith [hy.1] : (3:ℝ) ≤ y)
    · exact hxy
  exact hanti.integral_le_sum_Ico (a := 4) (b := N + 1) (by omega)

theorem tail_log_div_le_logDivSuccSum (N : ℕ) (hNmain : 4 ≤ N) :
    (∑ n ∈ Finset.Ico 4 (N + 1), Real.log (n : ℝ) / (n : ℝ)) ≤
      logDivSuccSum N := by
  rw [logDivSuccSum_eq_sum_Icc]
  have hsubset : Finset.Ico 4 (N + 1) ⊆ Finset.Icc 1 N := by
    intro n hn
    have hni := Finset.mem_Ico.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
  intro n hn1 hn2
  have hnpos : (0 : ℝ) ≤ n := by positivity
  have hn1real : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn1).1
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg hn1real) hnpos

theorem log_four_sq_div_two_le_one : (Real.log 4) ^ 2 / 2 ≤ 1 := by
  have hlog4 : Real.log 4 < (1.4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    have h2 := Real.log_two_lt_d9
    rw [Real.log_pow]
    norm_num at h2 ⊢
    linarith
  have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

theorem half_log_sq_sub_one_le_logDivSuccSum {N : ℕ} (hN : 4 ≤ N) :
    (Real.log N) ^ 2 / 2 - 1 ≤ logDivSuccSum N := by
  have hINT := integral_four_log_div_le_tail N hN
  have htail := tail_log_div_le_logDivSuccSum N hN
  have hint := integral_log_div_self (a := (4 : ℝ)) (b := ((N + 1 : ℕ) : ℝ))
    (by norm_num) (by exact_mod_cast (by omega : 4 ≤ N + 1))
  have h4 := log_four_sq_div_two_le_one
  have hsucc : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by norm_num
  have hlogle : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hsucc
  have hpos : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsq := pow_le_pow_left₀ hpos hlogle 2
  rw [hint] at hINT
  have hstep : (Real.log N) ^ 2 / 2 - 1 ≤
      ((Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 - (Real.log 4) ^ 2) / 2 := by
    nlinarith
  exact hstep.trans (hINT.trans htail)



/-- The odd weighted reciprocal sum reindexed by the first odd integers. -/
theorem oddLogDivSum_eq_range_weighted (N : ℕ) :
    oddLogDivSum N =
      ∑ j ∈ Finset.range ((N + 1) / 2),
        Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
  unfold oddLogDivSum
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  · intro a ha b hb hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega

/-- Sharper upper bound for the odd logarithmic reciprocal sum.  The linear
coefficient `1/2` is not optimal, but the leading quadratic coefficient `1/4`
is exact. -/
theorem oddLogDivSum_le_quarter_log_sq_add_half_log_add_seven
    {N : ℕ} (hN : 32 ≤ N) :
    oddLogDivSum N ≤
      (Real.log N) ^ 2 / 4 + (1 / 2 : ℝ) * Real.log N + 7 := by
  rw [oddLogDivSum_eq_range_weighted]
  set m : ℕ := (N + 1) / 2 with hm
  have hm16 : 16 ≤ m := by
    rw [hm]
    omega
  have hm4 : 4 ≤ m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  rw [sum_range_log_div_two_mul_add_one_eq_weighted_sub]
  change logDivSuccSum (2 * m) - (1 / 2 : ℝ) * logDivSuccSum m -
      (1 / 2 : ℝ) * Real.log 2 * (harmonic m : ℝ) ≤
    (Real.log N) ^ 2 / 4 + (1 / 2 : ℝ) * Real.log N + 7
  have hA2 := sum_range_log_div_succ_le_half_log_sq_add_six (2 * m)
  change logDivSuccSum (2 * m) ≤ (Real.log (2 * m : ℕ)) ^ 2 / 2 + 6 at hA2
  have hA1 := half_log_sq_sub_one_le_logDivSuccSum (N := m) hm4
  have hH : Real.eulerMascheroniConstant + Real.log m < (harmonic m : ℝ) := by
    apply eulerMascheroni_add_log_le_harmonic
    omega
  have hlog2m : Real.log (2 * m : ℕ) = Real.log 2 + Real.log m := by
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by norm_num
    rw [hcast, Real.log_mul (by positivity) hmpos.ne']
  have hgamma : (1 / 2 : ℝ) < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
    rwa [Real.log_exp] at hlt
  have hexpanded : logDivSuccSum (2 * m) - (1 / 2 : ℝ) * logDivSuccSum m -
        (1 / 2 : ℝ) * Real.log 2 * (harmonic m : ℝ) ≤
      (Real.log m) ^ 2 / 4 + (1 / 2 : ℝ) * Real.log 2 * Real.log m + 7 := by
    rw [hlog2m] at hA2
    nlinarith
  have hmle : m ≤ N := by
    rw [hm]
    omega
  have hmleR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmle
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogmnonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogmn : Real.log m ≤ Real.log N := Real.log_le_log hmpos hmleR
  have hsqle : (Real.log m) ^ 2 / 4 ≤ (Real.log N) ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ hlogmnonneg hlogmn 2
    nlinarith
  have hlinle : (1 / 2 : ℝ) * Real.log 2 * Real.log m ≤
      (1 / 2 : ℝ) * Real.log N := by
    nlinarith
  exact hexpanded.trans (by nlinarith)



end PsiQ2
