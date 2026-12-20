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

theorem half_log_odd_step {b : ℝ} (hb : 0 < b) :
    (1 / 2 : ℝ) * (Real.log (b + 2) - Real.log b) ≤ 1 / b := by
  have hb2pos : 0 < b + 2 := by positivity
  have hlogdiff : Real.log (b + 2) - Real.log b = Real.log ((b + 2) / b) := by
    rw [Real.log_div hb2pos.ne' hb.ne']
  have hratio : (b + 2) / b = 1 + 2 / b := by
    field_simp [hb.ne']
  have hlogle : Real.log ((b + 2) / b) ≤ 2 / b := by
    rw [hratio]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / b by positivity)
    linarith
  rw [hlogdiff]
  have hdiv : (2 : ℝ) / b = 2 * (1 / b) := by ring
  rw [hdiv] at hlogle
  nlinarith

theorem sum_range_inv_odd_eq_sum_inv_odd (N : ℕ) :
    (∑ j ∈ Finset.range ((N + 1) / 2),
      (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) =
      ∑ a ∈ sgOddUpto N, (1 : ℝ) / a := by
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  · intro a ha b hb hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega

theorem half_log_two_mul_add_one_add_c_le_sum_range {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) + 1) +
        (1 - (1 / 2 : ℝ) * Real.log 3) ≤
      ∑ j ∈ Finset.range m,
        (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
      norm_num [Finset.sum_range_succ]
  | succ m hm ih =>
      rw [Finset.sum_range_succ]
      have hmreal : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by norm_num
      rw [hmreal]
      have hbpos : 0 < (2 * (m : ℝ) + 1) := by positivity
      have hstep0 := half_log_odd_step (b := 2 * (m : ℝ) + 1) hbpos
      have hcastterm : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by norm_num
      rw [hcastterm]
      have hstep : (1 / 2 : ℝ) *
          (Real.log (2 * ((m : ℝ) + 1) + 1) -
            Real.log (2 * (m : ℝ) + 1)) ≤
          (1 : ℝ) / (2 * (m : ℝ) + 1) := by
        have harg : (2 * (m : ℝ) + 1) + 2 = 2 * ((m : ℝ) + 1) + 1 := by ring
        rw [← harg]
        exact hstep0
      have htarget : (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1) + 1) +
            (1 - (1 / 2 : ℝ) * Real.log 3) ≤
          (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) + 1) +
            (1 - (1 / 2 : ℝ) * Real.log 3) +
            (1 : ℝ) / (2 * (m : ℝ) + 1) := by
        linarith
      exact htarget.trans (add_le_add ih le_rfl)

theorem half_log_succ_add_c_le_sum_inv_odd {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) +
        (1 - (1 / 2 : ℝ) * Real.log 3) ≤
      ∑ a ∈ sgOddUpto N, (1 : ℝ) / a := by
  let m : ℕ := (N + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hmain := half_log_two_mul_add_one_add_c_le_sum_range hm1
  rw [sum_range_inv_odd_eq_sum_inv_odd N] at hmain
  change (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) + 1) +
      (1 - (1 / 2 : ℝ) * Real.log 3) ≤
    ∑ a ∈ sgOddUpto N, (1 : ℝ) / a at hmain
  have hNle : (N + 1 : ℕ) ≤ 2 * m + 1 := by
    dsimp [m]
    omega
  have hN1pos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hNleR : ((N + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hNle
  have hlogle : Real.log ((N + 1 : ℕ) : ℝ) ≤
      Real.log (2 * (m : ℝ) + 1) := Real.log_le_log hN1pos hNleR
  nlinarith


theorem log_div_antitoneOn_one_Icc {R : ℝ} :
    AntitoneOn (fun t : ℝ => Real.log (R / t) / t) (Set.Icc 1 R) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx.1
  have hy1 : (1 : ℝ) ≤ y := hy.1
  have hxR : x ≤ R := hx.2
  have hyR : y ≤ R := hy.2
  have hxpos : 0 < x := by positivity
  have hypos : 0 < y := by positivity
  have hRpos : 0 < R := by linarith
  have hRx1 : (1 : ℝ) ≤ R / x := by
    rw [le_div_iff₀ hxpos]
    simpa using hxR
  have hLnonneg : 0 ≤ Real.log (R / x) := Real.log_nonneg hRx1
  have hqge1 : (1 : ℝ) ≤ y / x := by
    rw [le_div_iff₀ hxpos]
    simpa using hxy
  have hqpos : 0 < y / x := by positivity
  have hqlognonneg : 0 ≤ Real.log (y / x) := Real.log_nonneg hqge1
  have hprodid : R / y = (R / x) / (y / x) := by
    field_simp [hRpos.ne', hxpos.ne', hypos.ne']
  have hlogy : Real.log (R / y) = Real.log (R / x) - Real.log (y / x) := by
    rw [hprodid,
      Real.log_div (by positivity : R / x ≠ 0) (by positivity : y / x ≠ 0)]
  have hqL : Real.log (R / x) ≤ (y / x) * Real.log (R / x) := by
    nth_rewrite 1 [← one_mul (Real.log (R / x))]
    exact mul_le_mul_of_nonneg_right hqge1 hLnonneg
  have hmulxy : x * Real.log (R / y) ≤ y * Real.log (R / x) := by
    calc
      x * Real.log (R / y) = x * (Real.log (R / x) - Real.log (y / x)) := by
        rw [hlogy]
      _ ≤ x * Real.log (R / x) := by
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hqlognonneg) hxpos.le
      _ ≤ x * ((y / x) * Real.log (R / x)) :=
        mul_le_mul_of_nonneg_left hqL hxpos.le
      _ = y * Real.log (R / x) := by
        field_simp [hxpos.ne']
  have hxypos : 0 < x * y := mul_pos hxpos hypos
  calc
    Real.log (R / y) / y = (x * Real.log (R / y)) / (x * y) := by
      field_simp [hxpos.ne', hypos.ne']
    _ ≤ (y * Real.log (R / x)) / (x * y) :=
      div_le_div_of_nonneg_right hmulxy hxypos.le
    _ = Real.log (R / x) / x := by
      field_simp [hxpos.ne', hypos.ne']

theorem posLogDiv_two_mul_add_one_antitone (R : ℝ) (hRpos : 0 < R) (m : ℕ) :
    AntitoneOn
      (fun u : ℝ => max (Real.log (R / (2 * u + 1)) / (2 * u + 1)) 0)
      (Set.Icc (1 : ℝ) ((m + 1 : ℕ) : ℝ)) := by
  intro u hu v hv huv
  let x : ℝ := 2 * u + 1
  let y : ℝ := 2 * v + 1
  have hxpos : 0 < x := by
    dsimp [x]
    have hu1 : (1 : ℝ) ≤ u := hu.1
    nlinarith
  have hypos : 0 < y := by
    dsimp [y]
    have hv1 : (1 : ℝ) ≤ v := hv.1
    nlinarith
  have hxy : x ≤ y := by
    dsimp [x, y]
    nlinarith
  have hgoalpos : 0 ≤ max (Real.log (R / x) / x) 0 := le_max_right _ _
  by_cases hyR : y ≤ R
  · have hxR : x ≤ R := hxy.trans hyR
    have hxmem : x ∈ Set.Icc (1 : ℝ) R := by
      constructor
      · dsimp [x]
        have hu1 : (1 : ℝ) ≤ u := hu.1
        nlinarith
      · exact hxR
    have hymem : y ∈ Set.Icc (1 : ℝ) R := by
      constructor
      · dsimp [y]
        have hv1 : (1 : ℝ) ≤ v := hv.1
        nlinarith
      · exact hyR
    have hanti := log_div_antitoneOn_one_Icc (R := R) hxmem hymem hxy
    exact max_le_max hanti le_rfl
  · have hyneg : Real.log (R / y) / y ≤ 0 := by
      have hRy : R / y ≤ 1 := by
        rw [div_le_one hypos]
        exact le_of_not_ge hyR
      have hlogneg : Real.log (R / y) ≤ 0 := by
        exact Real.log_nonpos (by positivity) hRy
      exact div_nonpos_of_nonpos_of_nonneg hlogneg hypos.le
    have hymax : max (Real.log (R / y) / y) 0 = 0 := max_eq_right hyneg
    by_cases hxR : x ≤ R
    · dsimp [x, y]
      rw [hymax]
      exact le_max_right _ _
    · have hxneg : Real.log (R / x) / x ≤ 0 := by
        have hRx : R / x ≤ 1 := by
          rw [div_le_one hxpos]
          exact le_of_not_ge hxR
        have hlogneg : Real.log (R / x) ≤ 0 := by
          exact Real.log_nonpos (by positivity) hRx
        exact div_nonpos_of_nonpos_of_nonneg hlogneg hxpos.le
      have hxmax : max (Real.log (R / x) / x) 0 = 0 := max_eq_right hxneg
      dsimp [x, y]
      rw [hymax, hxmax]


/-- Positive-part logarithmic square used in the discrete two-step telescope. -/
noncomputable def sgLogTelescopeF (R a : ℕ) : ℝ :=
  (max (Real.log ((R : ℝ) / (a : ℝ))) 0) ^ 2 / 4

theorem log_div_ge_telescope_step {R a : ℕ} (ha : 1 ≤ a) (haR : a ≤ R) :
    sgLogTelescopeF R a - sgLogTelescopeF R (a + 2) ≤
      Real.log ((R : ℝ) / (a : ℝ)) / (a : ℝ) := by
  set x : ℝ := Real.log ((R : ℝ) / (a : ℝ))
  set δ : ℝ := Real.log (((a : ℝ) + 2) / (a : ℝ))
  have haposNat : 0 < a := by omega
  have hapos : 0 < (a : ℝ) := by positivity
  have haone : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hRposNat : 0 < R := by omega
  have hRpos : 0 < (R : ℝ) := by positivity
  have hRge : (a : ℝ) ≤ R := by exact_mod_cast haR
  have hratio1 : (1 : ℝ) ≤ (R : ℝ) / a := by
    rw [le_div_iff₀ hapos]
    simpa using hRge
  have hxnonneg : 0 ≤ x := by
    dsimp [x]
    exact Real.log_nonneg hratio1
  have hratiodelta1 : (1 : ℝ) < ((a : ℝ) + 2) / a := by
    rw [one_lt_div hapos]
    linarith
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact Real.log_pos hratiodelta1
  have hδle : δ ≤ 2 / (a : ℝ) := by
    have hlogle := Real.log_le_sub_one_of_pos
      (show 0 < ((a : ℝ) + 2) / (a : ℝ) by positivity)
    have hsub : ((a : ℝ) + 2) / (a : ℝ) - 1 = 2 / (a : ℝ) := by
      field_simp [ne_of_gt hapos]
      ring
    dsimp [δ]
    rwa [hsub] at hlogle
  have hcasta2 : (((a + 2 : ℕ) : ℝ)) = (a : ℝ) + 2 := by norm_num
  have hnext : Real.log ((R : ℝ) / (((a + 2 : ℕ) : ℝ))) = x - δ := by
    have ha2pos : 0 < ((a + 2 : ℕ) : ℝ) := by positivity
    rw [hcasta2]
    have hxexp : x = Real.log (R : ℝ) - Real.log (a : ℝ) := by
      dsimp [x]
      exact Real.log_div (ne_of_gt hRpos) (ne_of_gt hapos)
    have hδexp : δ = Real.log ((a : ℝ) + 2) - Real.log (a : ℝ) := by
      dsimp [δ]
      exact Real.log_div (by positivity : (a : ℝ) + 2 ≠ 0) (ne_of_gt hapos)
    rw [Real.log_div (ne_of_gt hRpos) (by positivity : (a : ℝ) + 2 ≠ 0)]
    rw [hxexp, hδexp]
    ring
  have hmaxa : max (Real.log ((R : ℝ) / (a : ℝ))) 0 = x :=
    max_eq_left hxnonneg
  unfold sgLogTelescopeF
  rw [hmaxa]
  by_cases hxδ : δ ≤ x
  · have hmaxnext : max (Real.log ((R : ℝ) / (((a + 2 : ℕ) : ℝ)))) 0 = x - δ := by
      rw [hnext]
      exact max_eq_left (by linarith)
    rw [hmaxnext]
    have halg : x ^ 2 / 4 - (x - δ) ^ 2 / 4 = δ * x / 2 - δ ^ 2 / 4 := by ring
    rw [halg]
    have hfirst : δ * x / 2 - δ ^ 2 / 4 ≤ δ * x / 2 := by
      nlinarith [sq_nonneg δ]
    have hsecond : δ * x / 2 ≤ x / (a : ℝ) := by
      have hxhalf : 0 ≤ x / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hδle hxhalf
      have hrewrite : (2 / (a : ℝ)) * (x / 2) = x / (a : ℝ) := by
        field_simp [ne_of_gt hapos]
      have hcomm : δ * x / 2 = δ * (x / 2) := by ring
      rw [hcomm]
      exact hrewrite ▸ hmul
    exact hfirst.trans hsecond
  · have hxlt : x < δ := lt_of_not_ge hxδ
    have hmaxnext : max (Real.log ((R : ℝ) / (((a + 2 : ℕ) : ℝ)))) 0 = 0 := by
      rw [hnext]
      exact max_eq_right (by linarith)
    rw [hmaxnext]
    simp
    have hxsqle : x ^ 2 ≤ x * δ := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hxlt) hxnonneg
      have hxx : x * x = x ^ 2 := by ring
      rwa [hxx] at hmul
    have hxδquarter : x * δ / 4 ≤ x / (2 * (a : ℝ)) := by
      have hxquarter : 0 ≤ x / 4 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hδle hxquarter
      have hrewrite : (2 / (a : ℝ)) * (x / 4) = x / (2 * (a : ℝ)) := by
        field_simp [ne_of_gt hapos]
        ring
      have hcomm : x * δ / 4 = δ * (x / 4) := by ring
      rw [hcomm]
      exact hrewrite ▸ hmul
    have hhalfle : x / (2 * (a : ℝ)) ≤ x / (a : ℝ) := by
      have hposhalf : 0 < 2 * (a : ℝ) := by positivity
      have hlehalf : (a : ℝ) ≤ 2 * (a : ℝ) := by linarith
      exact div_le_div_of_nonneg_left hxnonneg hapos hlehalf
    calc
      x ^ 2 / 4 ≤ x * δ / 4 := by nlinarith
      _ ≤ x / (2 * (a : ℝ)) := hxδquarter
      _ ≤ x / (a : ℝ) := hhalfle

theorem sum_range_head_add_shift (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), f j) =
      f 0 + ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

theorem sum_range_odd_telescope (F : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m,
        (F (2 * (i + 1) + 1) - F (2 * (i + 1) + 3))) =
      F 3 - F (2 * m + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hstart : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      have hend1 : 2 * (m + 1) + 3 = 2 * (m + 1) + 3 := rfl
      have hnewend : 2 * (m + 1) + 3 = 2 * m + 5 := by ring
      have hfinal : 2 * (m + 1) + 3 = 2 * m + 5 := by ring
      rw [hstart, hfinal]
      have htargetend : 2 * (m + 1) + 3 = 2 * m + 5 := by ring
      change F 3 - F (2 * m + 3) + (F (2 * m + 3) - F (2 * m + 5)) =
        F 3 - F (2 * m + 5)
      ring

/-- The logarithmically weighted sum over positive odd integers up to `R`. -/
noncomputable def sgOddLogRatioSum (R : ℕ) : ℝ :=
  ∑ a ∈ sgOddUpto R, Real.log ((R : ℝ) / (a : ℝ)) / (a : ℝ)

theorem sgOddLogRatioSum_eq_range (R : ℕ) :
    sgOddLogRatioSum R =
      ∑ j ∈ Finset.range ((R + 1) / 2),
        Real.log ((R : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) /
          ((2 * j + 1 : ℕ) : ℝ) := by
  unfold sgOddLogRatioSum
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  intro a ha b hb hab
  change 2 * a + 1 = 2 * b + 1 at hab
  omega

/-- Lemma 2b: the discrete telescope over the odd terms `a = 3, 5, ...`.
The endpoint contribution is zero because the largest odd `a ≤ R` is less than
two below the upper endpoint of the telescoping chain. -/
theorem sum_odd_three_le_log_div_ge {R : ℕ} (hR : 3 ≤ R) :
    (Real.log R - Real.log 3) ^ 2 / 4 ≤
      ∑ i ∈ Finset.range ((R - 1) / 2),
        Real.log ((R : ℝ) /
            ((2 * (i + 1) + 1 : ℕ) : ℝ)) /
          ((2 * (i + 1) + 1 : ℕ) : ℝ) := by
  let m : ℕ := (R - 1) / 2
  have hm1 : 1 ≤ m := by
    dsimp [m]
    omega
  have hmainle : 2 * m + 1 ≤ R := by
    dsimp [m]
    omega
  have htailgt : R < 2 * m + 3 := by
    dsimp [m]
    omega
  have hpointsum :
      (∑ i ∈ Finset.range m,
          (sgLogTelescopeF R (2 * (i + 1) + 1) -
            sgLogTelescopeF R (2 * (i + 1) + 3))) ≤
        ∑ i ∈ Finset.range m,
          Real.log ((R : ℝ) /
              ((2 * (i + 1) + 1 : ℕ) : ℝ)) /
            ((2 * (i + 1) + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have ha1 : 1 ≤ 2 * (i + 1) + 1 := by omega
    have haR : 2 * (i + 1) + 1 ≤ R := by omega
    exact log_div_ge_telescope_step (R := R) (a := 2 * (i + 1) + 1) ha1 haR
  have htele := sum_range_odd_telescope (fun a => sgLogTelescopeF R a) m
  rw [htele] at hpointsum
  have hFend : sgLogTelescopeF R (2 * m + 3) = 0 := by
    unfold sgLogTelescopeF
    have hdennatpos : 0 < 2 * m + 3 := by omega
    have hdenpos : 0 < ((2 * m + 3 : ℕ) : ℝ) := by positivity
    have hRltreal : (R : ℝ) < ((2 * m + 3 : ℕ) : ℝ) := by
      exact_mod_cast htailgt
    have hratiole : (R : ℝ) / ((2 * m + 3 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hdenpos]
      exact le_of_lt hRltreal
    have hlogle : Real.log ((R : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity) hratiole
    rw [max_eq_right hlogle]
    norm_num
  rw [hFend, sub_zero] at hpointsum
  have hF3 : sgLogTelescopeF R 3 = (Real.log R - Real.log 3) ^ 2 / 4 := by
    unfold sgLogTelescopeF
    have hR3 : (3 : ℝ) ≤ R := by exact_mod_cast hR
    have hcast3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hcast3]
    have hratio1 : (1 : ℝ) ≤ (R : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      simpa using hR3
    have hlognonneg : 0 ≤ Real.log ((R : ℝ) / 3) := Real.log_nonneg hratio1
    rw [max_eq_left hlognonneg]
    have hRpos : 0 < (R : ℝ) := by positivity
    rw [Real.log_div (ne_of_gt hRpos) (by norm_num : (3 : ℝ) ≠ 0)]
  rw [hF3] at hpointsum
  exact hpointsum

/-- Step 2: the weighted odd logarithmic sum, proved by the discrete two-step
telescope rather than by a sum-integral comparison. -/
theorem sum_odd_log_div_ge {R : ℕ} (hR : 3 ≤ R) :
    (Real.log R) ^ 2 / 4 +
        (1 - (1 / 2 : ℝ) * Real.log 3) * Real.log R +
        (Real.log 3) ^ 2 / 4 ≤
      sgOddLogRatioSum R := by
  let m : ℕ := (R - 1) / 2
  have hm1 : 1 ≤ m := by
    dsimp [m]
    omega
  have hcount : (R + 1) / 2 = m + 1 := by
    dsimp [m]
    omega
  have hmainle : 2 * m + 1 ≤ R := by
    dsimp [m]
    omega
  have htailgt : R < 2 * m + 3 := by
    dsimp [m]
    omega
  rw [sgOddLogRatioSum_eq_range R, hcount]
  rw [sum_range_head_add_shift
    (fun j => Real.log ((R : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) /
      ((2 * j + 1 : ℕ) : ℝ)) m]
  have hhead : Real.log ((R : ℝ) / ((2 * 0 + 1 : ℕ) : ℝ)) /
      ((2 * 0 + 1 : ℕ) : ℝ) = Real.log R := by
    norm_num
  rw [hhead]
  have hpointsum := sum_odd_three_le_log_div_ge hR
  have hcombined :
      Real.log R + (Real.log R - Real.log 3) ^ 2 / 4 ≤
        Real.log R +
          ∑ i ∈ Finset.range m,
            Real.log ((R : ℝ) /
                ((2 * (i + 1) + 1 : ℕ) : ℝ)) /
              ((2 * (i + 1) + 1 : ℕ) : ℝ) := by
    linarith
  have halg : (Real.log R) ^ 2 / 4 +
        (1 - (1 / 2 : ℝ) * Real.log 3) * Real.log R +
        (Real.log 3) ^ 2 / 4 =
      Real.log R + (Real.log R - Real.log 3) ^ 2 / 4 := by ring
  rwa [halg]

/-- Exact row rearrangement of the odd divisor hyperbola sum. -/
theorem sum_odd_tau_div_eq_sum_odd_rows (R : ℕ) :
    (∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n) =
      ∑ a ∈ sgOddUpto R, (1 : ℝ) / a *
        (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b) := by
  classical
  rw [← sum_oddHyperbolaPairs_eq_sum_odd_tau_div R]
  unfold oddHyperbolaPairs
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  rw [← filter_oddUpto_mul_le_eq_oddUpto_div (a := a) (R := R) hapos]
  rw [Finset.sum_filter]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hab : a * b ≤ R
  · simp [hab]
    rw [mul_comm]
  · simp [hab]

/-- Integer division plus one is an upper surrogate for real division. -/
lemma log_real_div_le_log_nat_div_add_one {R a : ℕ} (hR : 0 < R) (ha : 0 < a) :
    Real.log ((R : ℝ) / a) ≤
      Real.log ((((R / a) + 1 : ℕ) : ℝ)) := by
  have hlt0 : R < (R / a).succ * a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (R / a))
  have hlt : R < ((R / a) + 1) * a := by
    simpa [Nat.succ_eq_add_one] using hlt0
  have hltR : (R : ℝ) < ((((R / a) + 1) * a : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hapos : 0 < (a : ℝ) := by positivity
  have hcast : ((((R / a) + 1) * a : ℕ) : ℝ) =
      (((R / a) + 1 : ℕ) : ℝ) * (a : ℝ) := by norm_num
  rw [hcast] at hltR
  have hdivlt : (R : ℝ) / a < (((R / a) + 1 : ℕ) : ℝ) := by
    exact (div_lt_iff₀ hapos).mpr hltR
  have hleftpos : 0 < (R : ℝ) / a := by positivity
  exact Real.log_le_log hleftpos hdivlt.le

/-- The row rearrangement combined with the uniform odd harmonic lower bound.
This is the middle inequality in Step 3, before the weighted and unweighted
odd sums are estimated separately. -/
theorem half_log_ratio_add_c_mul_sum_inv_odd_le_sum_odd_tau_div (R : ℕ) :
    (1 / 2 : ℝ) * sgOddLogRatioSum R +
        (1 - (1 / 2 : ℝ) * Real.log 3) *
          (∑ a ∈ sgOddUpto R, (1 : ℝ) / a) ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  classical
  let c : ℝ := 1 - (1 / 2 : ℝ) * Real.log 3
  rw [sum_odd_tau_div_eq_sum_odd_rows R]
  have hle :
      (∑ a ∈ sgOddUpto R,
          (1 : ℝ) / a *
            ((1 / 2 : ℝ) * Real.log ((R : ℝ) / a) + c)) ≤
        ∑ a ∈ sgOddUpto R, (1 : ℝ) / a *
          (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have hdata := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp hdata.1
    have hapos : 0 < a := haI.1
    have haR : a ≤ R := haI.2
    have hqpos : 0 < R / a := Nat.div_pos haR hapos
    have hq1 : 1 ≤ R / a := hqpos
    have hstep1 := half_log_succ_add_c_le_sum_inv_odd (N := R / a) hq1
    have hlogle := log_real_div_le_log_nat_div_add_one (R := R) (a := a) (by omega : 0 < R) hapos
    have hinner :
        (1 / 2 : ℝ) * Real.log ((R : ℝ) / a) + c ≤
          ∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b := by
      have hfirst :
          (1 / 2 : ℝ) * Real.log ((R : ℝ) / a) + c ≤
            (1 / 2 : ℝ) * Real.log (((R / a) + 1 : ℕ) : ℝ) + c := by
        nlinarith
      exact hfirst.trans hstep1
    have hcoefnonneg : 0 ≤ (1 : ℝ) / a := by positivity
    exact mul_le_mul_of_nonneg_left hinner hcoefnonneg
  have hexpand :
      (∑ a ∈ sgOddUpto R,
          (1 : ℝ) / a *
            ((1 / 2 : ℝ) * Real.log ((R : ℝ) / a) + c)) =
        (1 / 2 : ℝ) * sgOddLogRatioSum R +
          c * (∑ a ∈ sgOddUpto R, (1 : ℝ) / a) := by
    unfold sgOddLogRatioSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    ring
  rw [hexpand] at hle
  simpa [c] using hle

theorem sgOddUpto_one : sgOddUpto 1 = {1} := by
  ext n
  constructor
  · intro hn
    have hf := Finset.mem_filter.mp hn
    have hi := Finset.mem_Icc.mp hf.1
    rcases hf.2 with ⟨k, hk⟩
    have hn1 : n = 1 := by omega
    exact Finset.mem_singleton.mpr hn1
  · intro hn
    have hn1 : n = 1 := by simpa using hn
    subst n
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ⟨0, rfl⟩⟩

theorem sgOddUpto_two : sgOddUpto 2 = {1} := by
  ext n
  constructor
  · intro hn
    have hf := Finset.mem_filter.mp hn
    have hi := Finset.mem_Icc.mp hf.1
    rcases hf.2 with ⟨k, hk⟩
    have hn1 : n = 1 := by omega
    exact Finset.mem_singleton.mpr hn1
  · intro hn
    have hn1 : n = 1 := by simpa using hn
    subst n
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ⟨0, rfl⟩⟩

theorem sum_odd_tau_div_one :
    (∑ n ∈ sgOddUpto 1, (n.divisors.card : ℝ) / n) = 1 := by
  rw [sgOddUpto_one, Finset.sum_singleton, Nat.divisors_one]
  norm_num

theorem sum_odd_tau_div_two :
    (∑ n ∈ sgOddUpto 2, (n.divisors.card : ℝ) / n) = 1 := by
  rw [sgOddUpto_two, Finset.sum_singleton, Nat.divisors_one]
  norm_num

/-- Step 3: the odd divisor sum with both the `(log R)^2/8` leading term and
an explicit positive linear term, valid for every positive natural `R`. -/
theorem oddTauSum_ge_log_sq_div_eight_add_linear {R : ℕ} (hR : 1 ≤ R) :
    (Real.log R) ^ 2 / 8 + (9 / 20 : ℝ) * Real.log R + 7 / 20 ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  by_cases hR3 : 3 ≤ R
  · let c : ℝ := 1 - (1 / 2 : ℝ) * Real.log 3
    have hW := sum_odd_log_div_ge (R := R) hR3
    have hmid0 := half_log_ratio_add_c_mul_sum_inv_odd_le_sum_odd_tau_div R
    have hmid :
        (1 / 2 : ℝ) * sgOddLogRatioSum R +
          c * (∑ a ∈ sgOddUpto R, (1 : ℝ) / a) ≤
          ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
      simpa [c] using hmid0
    have hH0 := half_log_succ_add_c_le_sum_inv_odd (N := R) hR
    have hRpos : 0 < (R : ℝ) := by positivity
    have hRleSucc : (R : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ R)
    have hlogRSucc : Real.log R ≤ Real.log ((R + 1 : ℕ) : ℝ) :=
      Real.log_le_log hRpos hRleSucc
    have hHweak :
        (1 / 2 : ℝ) * Real.log R + c ≤
          ∑ a ∈ sgOddUpto R, (1 : ℝ) / a := by
      dsimp [c]
      linarith
    have ht3hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
    have ht3lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    have hcpos : 0 < c := by
      dsimp [c]
      linarith
    have hcge : (9 / 20 : ℝ) ≤ c := by
      dsimp [c]
      linarith
    have hWhalf := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hHweighted := mul_le_mul_of_nonneg_left hHweak hcpos.le
    have hcore :
        (1 / 2 : ℝ) *
            ((Real.log R) ^ 2 / 4 +
              (1 - (1 / 2 : ℝ) * Real.log 3) * Real.log R +
              (Real.log 3) ^ 2 / 4) +
          c * ((1 / 2 : ℝ) * Real.log R + c) ≤
        ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
      linarith
    have halg :
        (1 / 2 : ℝ) *
            ((Real.log R) ^ 2 / 4 +
              (1 - (1 / 2 : ℝ) * Real.log 3) * Real.log R +
              (Real.log 3) ^ 2 / 4) +
          c * ((1 / 2 : ℝ) * Real.log R + c) =
        (Real.log R) ^ 2 / 8 + c * Real.log R +
          (Real.log 3) ^ 2 / 8 + c ^ 2 := by
      ring
    rw [halg] at hcore
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hLnonneg : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hlinear : (9 / 20 : ℝ) * Real.log R ≤ c * Real.log R :=
      mul_le_mul_of_nonneg_right hcge hLnonneg
    have hconst : (7 / 20 : ℝ) ≤ (Real.log 3) ^ 2 / 8 + c ^ 2 := by
      dsimp [c]
      nlinarith
    nlinarith
  · have hRcases : R = 1 ∨ R = 2 := by omega
    rcases hRcases with rfl | rfl
    · rw [sum_odd_tau_div_one]
      norm_num [Real.log_one]
    · rw [sum_odd_tau_div_two]
      have htlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hthi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
      nlinarith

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




/-- A tighter upper bound for the unweighted logarithmic reciprocal sum. -/
theorem logDivSuccSum_le_half_log_sq_add_two {N : ℕ} (hN : 4 ≤ N) :
    logDivSuccSum N ≤ (Real.log N) ^ 2 / 2 + 2 := by
  unfold logDivSuccSum
  have hunion : Finset.range N = Finset.Ico 0 3 ∪ Finset.Ico 3 N := by
    rw [Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (by omega : 0 ≤ 3) (by omega : 3 ≤ N)).symm
  rw [hunion, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 3 N)]
  have hfirst :
      (∑ j ∈ Finset.Ico 0 3,
        Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 2 := by
    rw [Nat.Ico_zero_eq_range]
    norm_num [Finset.sum_range_succ]
    have h2 := log_div_nat_succ_le_one 1
    have h3 := log_div_nat_succ_le_one 2
    norm_num at h2 h3 ⊢
    linarith
  have htail := sum_Ico_three_log_div_succ_le hN
  linarith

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
      (Real.log N) ^ 2 / 4 + (1 / 2 : ℝ) * Real.log N + 3 := by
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
    (Real.log N) ^ 2 / 4 + (1 / 2 : ℝ) * Real.log N + 3
  have hA2 := logDivSuccSum_le_half_log_sq_add_two (N := 2 * m) (by omega)
  change logDivSuccSum (2 * m) ≤ (Real.log (2 * m : ℕ)) ^ 2 / 2 + 2 at hA2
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
      (Real.log m) ^ 2 / 4 + (1 / 2 : ℝ) * Real.log 2 * Real.log m + 3 := by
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



/-- Lower expansion of the one-sided odd hyperbola rectangle using the sharp
finite odd harmonic bound.  The positive `17/16` shift is the part of the
constant harmonic term retained after integer-division rounding. -/
theorem half_log_add_margin_mul_recip_sub_logdiv_le_rectangle
    {R : ℕ} (hR : 1024 ≤ R) :
    (1 / 2 : ℝ) *
        ((Real.log R + (17 / 16 : ℝ)) *
          (∑ a ∈ sgOddUpto (Nat.sqrt R), (1 : ℝ) / a) -
          oddLogDivSum (Nat.sqrt R)) ≤
      oddHyperbolaRectangleSum R := by
  classical
  let q : ℕ := Nat.sqrt R
  let H : ℝ := ∑ a ∈ sgOddUpto q, (1 : ℝ) / a
  let T : ℝ := oddLogDivSum q
  have hq32 : 32 ≤ q := by
    dsimp [q]
    exact Nat.le_sqrt.mpr (by omega : 32 * 32 ≤ R)
  have hqpos : 0 < q := by omega
  have hqposR : (0 : ℝ) < q := by positivity
  unfold oddHyperbolaRectangleSum
  rw [sgOddSquareSide_eq_oddUpto_sqrt]
  change (1 / 2 : ℝ) * ((Real.log R + (17 / 16 : ℝ)) * H - T) ≤
    ∑ a ∈ sgOddUpto q,
      (1 : ℝ) / a * (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b)
  have hpoint : ∀ a ∈ sgOddUpto q,
      (1 : ℝ) / a * ((1 / 2 : ℝ) *
          (Real.log ((R : ℝ) / a) + (17 / 16 : ℝ))) ≤
        (1 : ℝ) / a * (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b) := by
    intro a ha
    have hdata := Finset.mem_filter.mp ha
    have haI := Finset.mem_Icc.mp hdata.1
    have hapos : 0 < a := haI.1
    have haq : a ≤ q := haI.2
    have haposreal : (0 : ℝ) < a := by positivity
    have hRpos : 0 < R := by omega
    have hqa : q * a ≤ R := by
      calc
        q * a ≤ q * q := Nat.mul_le_mul_left q haq
        _ ≤ R := Nat.sqrt_le R
    have hqdiv : q ≤ R / a := (Nat.le_div_iff_mul_le hapos).mpr hqa
    have hn32 : 32 ≤ R / a := hq32.trans hqdiv
    have hnpos : 0 < R / a := by omega
    set M : ℕ := R / a with hM
    have hMpos : 0 < (M : ℝ) := by positivity
    have hqM : (q : ℝ) ≤ M := by exact_mod_cast hqdiv
    -- Integer division loses less than a multiplicative factor `1 + 1/q`.
    have hlt_nat : R < (M + 1) * a := by
      dsimp [M]
      have hlt := Nat.div_lt_iff_lt_mul hapos |>.mp (Nat.lt_succ_self (R / a))
      simpa [Nat.succ_eq_add_one, mul_comm, mul_left_comm] using hlt
    have hlt_real : (R : ℝ) / a < (M : ℝ) + 1 := by
      have hltcast : (R : ℝ) < ((M + 1) * a : ℕ) := by exact_mod_cast hlt_nat
      have hcast : (((M + 1) * a : ℕ) : ℝ) = ((M : ℝ) + 1) * a := by norm_num
      rw [hcast] at hltcast
      exact (div_lt_iff₀ haposreal).mpr (by simpa [mul_comm] using hltcast)
    have hM1le : (M : ℝ) + 1 ≤ (M : ℝ) * (1 + 1 / (q : ℝ)) := by
      have hfrac : (1 : ℝ) ≤ (M : ℝ) / q := by
        rw [le_div_iff₀ hqposR]
        simpa using hqM
      calc
        (M : ℝ) + 1 ≤ (M : ℝ) + (M : ℝ) / q := by linarith
        _ = (M : ℝ) * (1 + 1 / (q : ℝ)) := by ring
    have hfloorlog : Real.log ((R : ℝ) / a) ≤
        Real.log M + 1 / (q : ℝ) := by
      have hupper : (R : ℝ) / a < (M : ℝ) * (1 + 1 / (q : ℝ)) :=
        hlt_real.trans_le hM1le
      have hleftpos : 0 < (R : ℝ) / a := by positivity
      have hloglt := Real.log_le_log hleftpos hupper.le
      have hfacpos : 0 < (M : ℝ) * (1 + 1 / (q : ℝ)) := by positivity
      have hlogfac : Real.log ((M : ℝ) * (1 + 1 / (q : ℝ))) =
          Real.log M + Real.log (1 + 1 / (q : ℝ)) := by
        rw [Real.log_mul hMpos.ne' (by positivity)]
      have hlog1p : Real.log (1 + 1 / (q : ℝ)) ≤ 1 / (q : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (q : ℝ) by positivity)
        linarith
      linarith
    have hoddlower := half_log_add_nine_sixteenth_le_sum_inv_odd (N := M) hn32
    have hinner : (1 / 2 : ℝ) *
          (Real.log ((R : ℝ) / a) + (17 / 16 : ℝ)) ≤
        ∑ b ∈ sgOddUpto M, (1 : ℝ) / b := by
      have hq32real : (32 : ℝ) ≤ q := by exact_mod_cast hq32
      have hinvq : 1 / (2 * (q : ℝ)) ≤ 1 / 64 := by
        have hq64 : (64 : ℝ) ≤ 2 * q := by linarith
        apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) hq64
      have hfloorhalf : (1 / 2 : ℝ) * Real.log ((R : ℝ) / a) ≤
          (1 / 2 : ℝ) * Real.log M + 1 / (2 * (q : ℝ)) := by
        have hhalfq : 1 / (2 * (q : ℝ)) = (1 / 2 : ℝ) * (1 / (q : ℝ)) := by ring
        rw [hhalfq]
        linarith
      have hmargin : 1 / (2 * (q : ℝ)) ≤ 1 / 32 := by
        linarith
      have htarget_le : (1 / 2 : ℝ) *
            (Real.log ((R : ℝ) / a) + (17 / 16 : ℝ)) ≤
          (1 / 2 : ℝ) * Real.log M + (9 / 16 : ℝ) := by
        linarith
      exact htarget_le.trans hoddlower
    exact mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (1 : ℝ) / a)
  have hsum := Finset.sum_le_sum hpoint
  have halgebra :
      (∑ a ∈ sgOddUpto q,
        (1 : ℝ) / a * ((1 / 2 : ℝ) *
          (Real.log ((R : ℝ) / a) + (17 / 16 : ℝ)))) =
        (1 / 2 : ℝ) * ((Real.log R + (17 / 16 : ℝ)) * H - T) := by
    have hrewrite :
        (∑ a ∈ sgOddUpto q,
          (1 : ℝ) / a * ((1 / 2 : ℝ) *
            (Real.log ((R : ℝ) / a) + (17 / 16 : ℝ)))) =
          ∑ a ∈ sgOddUpto q,
            (1 / 2 : ℝ) *
              ((Real.log R + (17 / 16 : ℝ)) / a - Real.log a / a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdata := Finset.mem_filter.mp ha
      have haI := Finset.mem_Icc.mp hdata.1
      have haposnat : 0 < a := haI.1
      have haposreal : (0 : ℝ) < a := by exact_mod_cast haposnat
      have hRposreal : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      have hlogdiv : Real.log ((R : ℝ) / a) = Real.log R - Real.log a := by
        rw [Real.log_div (ne_of_gt hRposreal) (ne_of_gt haposreal)]
      rw [hlogdiv]
      ring
    rw [hrewrite]
    calc
      (∑ a ∈ sgOddUpto q,
          (1 / 2 : ℝ) *
            ((Real.log R + (17 / 16 : ℝ)) / a - Real.log a / a)) =
          (1 / 2 : ℝ) *
            (∑ a ∈ sgOddUpto q,
              ((Real.log R + (17 / 16 : ℝ)) / a - Real.log a / a)) := by
        rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) *
            ((∑ a ∈ sgOddUpto q, (Real.log R + (17 / 16 : ℝ)) / a) -
              ∑ a ∈ sgOddUpto q, Real.log a / a) := by
        rw [Finset.sum_sub_distrib]
      _ = (1 / 2 : ℝ) * ((Real.log R + (17 / 16 : ℝ)) * H - T) := by
        congr 1
        congr 1
        · calc
            (∑ a ∈ sgOddUpto q, (Real.log R + (17 / 16 : ℝ)) / a) =
                ∑ a ∈ sgOddUpto q,
                  (Real.log R + (17 / 16 : ℝ)) * ((1 : ℝ) / a) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              ring
            _ = (Real.log R + (17 / 16 : ℝ)) * H := by
              dsimp [H]
              rw [← Finset.mul_sum]
  calc
    (1 / 2 : ℝ) * ((Real.log R + (17 / 16 : ℝ)) * H - T) =
        ∑ a ∈ sgOddUpto q,
          (1 : ℝ) / a * ((1 / 2 : ℝ) *
            (Real.log ((R : ℝ) / a) + (17 / 16 : ℝ))) :=
      halgebra.symm
    _ ≤ ∑ a ∈ sgOddUpto q,
        (1 : ℝ) / a * (∑ b ∈ sgOddUpto (R / a), (1 : ℝ) / b) := hsum


/-- The integer square root loses only a reciprocal logarithmic amount. -/
theorem half_log_sub_inv_nat_sqrt_le_log_nat_sqrt {R : ℕ} (hR : 1 ≤ R) :
    Real.log R / 2 - 1 / (Nat.sqrt R : ℝ) ≤ Real.log (Nat.sqrt R : ℝ) := by
  have hqposnat : 0 < Nat.sqrt R := by rwa [Nat.sqrt_pos]
  have hqpos : 0 < (Nat.sqrt R : ℝ) := by positivity
  have hRpos : 0 < (R : ℝ) := by positivity
  have hlt : √(R : ℝ) < (Nat.sqrt R : ℝ) + 1 :=
    Real.real_sqrt_lt_nat_sqrt_succ
  have hfactor : (Nat.sqrt R : ℝ) + 1 =
      (Nat.sqrt R : ℝ) * (1 + 1 / (Nat.sqrt R : ℝ)) := by
    field_simp [hqpos.ne']
  have hupper : √(R : ℝ) <
      (Nat.sqrt R : ℝ) * (1 + 1 / (Nat.sqrt R : ℝ)) := by
    rwa [hfactor] at hlt
  have hsqrtpos : 0 < √(R : ℝ) := Real.sqrt_pos.mpr hRpos
  have hlogle := Real.log_le_log hsqrtpos hupper.le
  have hlogsqrt : Real.log (√(R : ℝ)) = Real.log R / 2 := Real.log_sqrt hRpos.le
  have hlogmul : Real.log ((Nat.sqrt R : ℝ) * (1 + 1 / (Nat.sqrt R : ℝ))) =
      Real.log (Nat.sqrt R : ℝ) + Real.log (1 + 1 / (Nat.sqrt R : ℝ)) := by
    rw [Real.log_mul hqpos.ne' (by positivity)]
  have hlog1p : Real.log (1 + 1 / (Nat.sqrt R : ℝ)) ≤ 1 / (Nat.sqrt R : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < 1 + 1 / (Nat.sqrt R : ℝ) by positivity)
    linarith
  linarith

/-- The sharp finite lower bound for the weighted odd divisor sum.  No linear
negative term is needed from `2^24` onward. -/
theorem oddTauSum_ge_log_sq_div_eight {R : ℕ} (hR : 2 ^ 24 ≤ R) :
    (Real.log R) ^ 2 / 8 ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  classical
  let q : ℕ := Nat.sqrt R
  let H : ℝ := ∑ a ∈ sgOddUpto q, (1 : ℝ) / a
  let T : ℝ := oddLogDivSum q
  let L : ℝ := Real.log R
  let l : ℝ := Real.log q
  have hq4096 : 4096 ≤ q := by
    dsimp [q]
    exact Nat.le_sqrt.mpr (by omega : 4096 * 4096 ≤ R)
  have hq32 : 32 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hrect := half_log_add_margin_mul_recip_sub_logdiv_le_rectangle
    (R := R) (by omega : 1024 ≤ R)
  have hgeom := sum_oddHyperbolaPairs_eq_two_mul_rectangle_sub_sq R
  rw [sgOddSquareSide_eq_oddUpto_sqrt R] at hgeom
  change (1 / 2 : ℝ) * ((L + (17 / 16 : ℝ)) * H - T) ≤
    oddHyperbolaRectangleSum R at hrect
  have hE : (L + (17 / 16 : ℝ)) * H - T - H ^ 2 ≤
      ∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2) := by
    nlinarith
  have hHlow0 := half_log_add_nine_sixteenth_le_sum_inv_odd (N := q) hq32
  change (1 / 2 : ℝ) * l + (9 / 16 : ℝ) ≤ H at hHlow0
  have hHupper0 := sum_inv_odd_le_half_log_add_three_quarters (N := q) hq32
  change H ≤ (1 / 2 : ℝ) * l + (3 / 4 : ℝ) at hHupper0
  have hTupper0 := oddLogDivSum_le_quarter_log_sq_add_half_log_add_seven
    (N := q) hq32
  change T ≤ l ^ 2 / 4 + (1 / 2 : ℝ) * l + 3 at hTupper0
  have hlogqle : l ≤ L / 2 := by
    dsimp [l, L, q]
    exact log_nat_sqrt_le_half_log (R := R) (by omega : 1 ≤ R)
  have hsqrtlow := half_log_sub_inv_nat_sqrt_le_log_nat_sqrt (R := R)
    (by omega : 1 ≤ R)
  change L / 2 - 1 / (q : ℝ) ≤ l at hsqrtlow
  have hq4096real : (4096 : ℝ) ≤ q := by exact_mod_cast hq4096
  have hinvq : 1 / (q : ℝ) ≤ 1 / 4096 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4096) hq4096real
  have hqnonnegreal : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlnonneg : 0 ≤ l := by
    dsimp [l]
    exact Real.log_nonneg hqnonnegreal
  have hHnonneg : 0 ≤ H := by
    dsimp [H]
    refine Finset.sum_nonneg fun a ha => ?_
    positivity
  have h2l_le_L : 2 * l ≤ L := by linarith
  have hE2 : (2 * l + (17 / 16 : ℝ)) * H - T - H ^ 2 ≤
      ∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2) := by
    nlinarith
  have hfactornonneg : 0 ≤ 2 * l + (17 / 16 : ℝ) := by linarith
  have hHmul : (2 * l + (17 / 16 : ℝ)) *
        ((1 / 2 : ℝ) * l + (9 / 16 : ℝ)) ≤
      (2 * l + (17 / 16 : ℝ)) * H :=
    mul_le_mul_of_nonneg_left hHlow0 hfactornonneg
  have hHsq : H ^ 2 ≤ ((1 / 2 : ℝ) * l + (3 / 4 : ℝ)) ^ 2 := by
    exact pow_le_pow_left₀ hHnonneg hHupper0 2
  have hpoly : l ^ 2 / 2 + (13 / 32 : ℝ) * l - (759 / 256 : ℝ) ≤
      ∑ p ∈ oddHyperbolaPairs R, (1 : ℝ) / (p.1 * p.2) := by
    nlinarith
  have hRreal : ((2 ^ 24 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlogRmin : (16.6 : ℝ) ≤ L := by
    have hlogmono : Real.log ((2 ^ 24 : ℕ) : ℝ) ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by positivity) hRreal
    have hpowlog : Real.log ((2 ^ 24 : ℕ) : ℝ) = 24 * Real.log 2 := by
      have hcast : ((2 ^ 24 : ℕ) : ℝ) = (2 : ℝ) ^ 24 := by norm_num
      rw [hcast, Real.log_pow]
      norm_num
    have hlog2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [hpowlog] at hlogmono
    norm_num at hlogmono ⊢
    linarith
  have hdelta1 : L / 2 - l ≤ 1 / 4096 := by linarith
  have hfinalpoly : L ^ 2 / 8 ≤
      l ^ 2 / 2 + (13 / 32 : ℝ) * l - (759 / 256 : ℝ) := by
    nlinarith
  have hhyp := hfinalpoly.trans hpoly
  rwa [sum_oddHyperbolaPairs_eq_sum_odd_tau_div R] at hhyp


/-! ## Two-adic dyadic denominator estimates -/

theorem sgH_two : sgH 2 = (1 / 2 : ℝ) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have h := sgH_prime_pow (p := 2) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem even_upto_eq_image_two (R : ℕ) :
    (Finset.Icc 1 R).filter Even =
      (Finset.Icc 1 (R / 2)).image (fun m => 2 * m) := by
  ext n
  constructor
  · intro hn
    have hdata := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hdata.1
    have hndvd : 2 ∣ n := even_iff_two_dvd.mp hdata.2
    rcases hndvd with ⟨m, rfl⟩
    have hmpos : 0 < m := by omega
    have hmle : m ≤ R / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      omega
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hmpos, hmle⟩, rfl⟩
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    have hmI := Finset.mem_Icc.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have h2m : 2 * m ≤ R := by
        have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hmI.2
        omega
      exact h2m
    · exact even_iff_two_dvd.mpr ⟨m, rfl⟩

theorem sum_sgH_even_upto (R : ℕ) :
    (∑ n ∈ (Finset.Icc 1 R).filter Even, sgH n) =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 (R / 2), sgH m := by
  rw [even_upto_eq_image_two]
  have hinj : Set.InjOn (fun m => 2 * m) ↑(Finset.Icc 1 (R / 2)) := by
    intro a ha b hb hab
    change 2 * a = 2 * b at hab
    omega
  rw [Finset.sum_image (f := fun n : ℕ => (sgH n : ℝ)) hinj]
  calc
    (∑ x ∈ Finset.Icc 1 (R / 2), sgH (2 * x)) =
        ∑ x ∈ Finset.Icc 1 (R / 2), (1 / 2 : ℝ) * sgH x := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      have h2m0 : 2 * m ≠ 0 := by omega
      have hm0 : m ≠ 0 := by omega
      rw [sgH_mul_of_ne_zero (m := 2) (n := m) (by norm_num : 2 ≠ 0) hm0, sgH_two]
    _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 (R / 2), sgH m := by
      rw [Finset.mul_sum]


noncomputable def sgHIccSum (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, sgH n
noncomputable def sgHOddSum (N : ℕ) : ℝ := ∑ n ∈ sgOddUpto N, sgH n

theorem sgHIccSum_eq_odd_add_half_div_two (R : ℕ) :
    sgHIccSum R = sgHOddSum R + (1 / 2 : ℝ) * sgHIccSum (R / 2) := by
  unfold sgHIccSum sgHOddSum sgOddUpto
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R)
    (fun n => Odd n) (fun n => sgH n)
  have hnotset : (Finset.Icc 1 R).filter (fun n => ¬ Odd n) =
      (Finset.Icc 1 R).filter Even := by
    ext n
    simp [not_odd_iff_even]
  rw [hnotset] at hsplit
  have heven := sum_sgH_even_upto R
  linarith

theorem sgHIccSum_two_pow_eq_odd_add_half_pred {k : ℕ} (hk : 1 ≤ k) :
    sgHIccSum (2 ^ k) =
      sgHOddSum (2 ^ k) + (1 / 2 : ℝ) * sgHIccSum (2 ^ (k - 1)) := by
  have hrec := sgHIccSum_eq_odd_add_half_div_two (2 ^ k)
  have hdiv : (2 ^ k) / 2 = 2 ^ (k - 1) := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk]
      rw [pow_succ, mul_comm]
      congr 1
    nth_rewrite 1 [hpow]
    exact Nat.mul_div_cancel_left (2 ^ (k - 1)) (by norm_num : 0 < 2)
  rwa [hdiv] at hrec


theorem log_two_pow_nat (k : ℕ) :
    Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
  rw [hcast, Real.log_pow]

theorem sgHOddSum_le_sgHIccSum (N : ℕ) :
    sgHOddSum N ≤ sgHIccSum N := by
  unfold sgHOddSum sgHIccSum
  exact sum_sgH_odd_le_sum_sgH_Icc N

lemma quarter_log_sq_add_step_algebra (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 / 4 + x / 2 + 2 / 5 ≤
      x ^ 2 / 8 + (9 / 20 : ℝ) * x + 7 / 20 +
        (1 / 2 : ℝ) * (((x - Real.log 2) ^ 2 / 4) +
          (x - Real.log 2) / 2 + 2 / 5) := by
  have htlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hthi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hcpos : 0 < (1 / 5 : ℝ) - Real.log 2 / 4 := by linarith
  have hdpos : 0 < (3 / 20 : ℝ) + (Real.log 2) ^ 2 / 8 - Real.log 2 / 4 := by
    nlinarith
  have hprodnonneg : 0 ≤ ((1 / 5 : ℝ) - Real.log 2 / 4) * x :=
    mul_nonneg hcpos.le hx
  nlinarith

/-- The even-part denominator bound at every dyadic level, with no large
base-case computation. -/
theorem sgHIccSum_two_pow_ge_quarter_log_sq_add (k : ℕ) :
    (((k : ℝ) * Real.log 2) ^ 2 / 4 + ((k : ℝ) * Real.log 2) / 2 + 2 / 5) ≤
      sgHIccSum (2 ^ k) := by
  induction k with
  | zero =>
      have hbase : sgHIccSum 1 = 1 := by
        simp [sgHIccSum, sgH_one]
      simpa [hbase] using (show (2 / 5 : ℝ) ≤ 1 by norm_num)
  | succ k ih =>
      have hrec0 := sgHIccSum_two_pow_eq_odd_add_half_pred (k := k + 1) (by omega)
      have hrec : sgHIccSum (2 ^ (k + 1)) =
          sgHOddSum (2 ^ (k + 1)) + (1 / 2 : ℝ) * sgHIccSum (2 ^ k) := by
        simpa using hrec0
      have hpowsucc : 1 ≤ 2 ^ (k + 1) := by
        have hpos : 0 < 2 ^ (k + 1) := by positivity
        omega
      have hS0 := oddTauSum_ge_log_sq_div_eight_add_linear (R := 2 ^ (k + 1)) hpowsucc
      rw [log_two_pow_nat (k + 1)] at hS0
      have htau := sum_tau_div_odd_le_sum_sgH_odd (2 ^ (k + 1))
      have hodd :
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 8 +
            (9 / 20 : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) + 7 / 20) ≤
            sgHOddSum (2 ^ (k + 1)) := by
        unfold sgHOddSum
        exact hS0.trans htau
      have hcomb :
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 / 8 +
              (9 / 20 : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) + 7 / 20) +
            (1 / 2 : ℝ) *
              ((((k : ℝ) * Real.log 2) ^ 2 / 4) +
                ((k : ℝ) * Real.log 2) / 2 + 2 / 5) ≤
            sgHIccSum (2 ^ (k + 1)) := by
        rw [hrec]
        linarith
      let x : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log 2
      have hxnonneg : 0 ≤ x := by
        dsimp [x]
        positivity
      have halg0 := quarter_log_sq_add_step_algebra x hxnonneg
      have hxprev : x - Real.log 2 = (k : ℝ) * Real.log 2 := by
        dsimp [x]
        have hsucccast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by norm_num
        rw [hsucccast]
        ring
      rw [hxprev] at halg0
      dsimp [x] at halg0
      linarith

/-- The clean positive-coefficient lower bound for the truncated Selberg
denominator at every dyadic cutoff. -/
theorem truncatedSelbergDenominator_ge_log_sq_div_four
    (x z k : ℕ) (hz : 2 ^ k ≤ z) :
    (Real.log (2 ^ k : ℕ)) ^ 2 / 4 + Real.log (2 ^ k : ℕ) / 2 + 2 / 5 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) := by
  rw [log_two_pow_nat k]
  have hS := sgHIccSum_two_pow_ge_quarter_log_sq_add k
  have hR1 : 1 ≤ 2 ^ k := by
    have hpos : 0 < 2 ^ k := by positivity
    omega
  have hden := sum_sgH_Icc_le_truncatedSelbergDenominator x z (2 ^ k) hz hR1
  exact hS.trans hden

theorem oddTau_lower_le_sgHOddSum_two_pow {m : ℕ} (hm : 24 ≤ m) :
    (((m : ℝ) * Real.log 2) ^ 2 / 8) ≤ sgHOddSum (2 ^ m) := by
  have hpow : 2 ^ 24 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have htau := oddTauSum_ge_log_sq_div_eight (R := 2 ^ m) hpow
  rw [log_two_pow_nat m] at htau
  unfold sgHOddSum
  exact htau.trans (sum_tau_div_odd_le_sum_sgH_odd (2 ^ m))

theorem sgHIccSum_two_pow32_base :
    (((32 : ℝ) * Real.log 2) ^ 2 / 4 - (32 : ℝ) * Real.log 2) ≤
      sgHIccSum (2 ^ 32) := by
  have hrec32 := sgHIccSum_two_pow_eq_odd_add_half_pred (k := 32) (by norm_num)
  have hrec31 := sgHIccSum_two_pow_eq_odd_add_half_pred (k := 31) (by norm_num)
  norm_num at hrec32 hrec31
  have hO30le := sgHOddSum_le_sgHIccSum (2 ^ 30)
  norm_num at hO30le
  have hchain : sgHOddSum (2 ^ 32) + (1 / 2 : ℝ) * sgHOddSum (2 ^ 31) +
        (1 / 4 : ℝ) * sgHOddSum (2 ^ 30) ≤ sgHIccSum (2 ^ 32) := by
    norm_num at hrec32 hrec31 ⊢
    nlinarith
  have hO32 := oddTau_lower_le_sgHOddSum_two_pow (m := 32) (by norm_num)
  have hO31 := oddTau_lower_le_sgHOddSum_two_pow (m := 31) (by norm_num)
  have hO30 := oddTau_lower_le_sgHOddSum_two_pow (m := 30) (by norm_num)
  have htlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hthi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  nlinarith


theorem sgHIccSum_two_pow_ge_quarter_log_sq_sub_log {k : ℕ} (hk : 32 ≤ k) :
    (((k : ℝ) * Real.log 2) ^ 2 / 4 - (k : ℝ) * Real.log 2) ≤
      sgHIccSum (2 ^ k) := by
  induction k, hk using Nat.le_induction with
  | base =>
      exact sgHIccSum_two_pow32_base
  | succ k hk ih =>
      have hrec := sgHIccSum_two_pow_eq_odd_add_half_pred (k := k + 1) (by omega)
      norm_num at hrec
      have hO := oddTau_lower_le_sgHOddSum_two_pow (m := k + 1) (by omega)
      have hkreal : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have htlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hthi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
      have hsucccast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by norm_num
      rw [hsucccast] at hO ⊢
      have hstepalg : 0 ≤
          (((k : ℝ) + 1) * Real.log 2) ^ 2 / 8 +
            (1 / 2 : ℝ) * (((k : ℝ) * Real.log 2) ^ 2 / 4 -
              (k : ℝ) * Real.log 2) -
            ((((k : ℝ) + 1) * Real.log 2) ^ 2 / 4 -
              ((k : ℝ) + 1) * Real.log 2) := by
        have hfactor :
            (((k : ℝ) + 1) * Real.log 2) ^ 2 / 8 +
              (1 / 2 : ℝ) * (((k : ℝ) * Real.log 2) ^ 2 / 4 -
                (k : ℝ) * Real.log 2) -
              ((((k : ℝ) + 1) * Real.log 2) ^ 2 / 4 -
                ((k : ℝ) + 1) * Real.log 2) =
            Real.log 2 * (2 * (k : ℝ) * (2 - Real.log 2) +
              (8 - Real.log 2)) / 8 := by
          ring
        rw [hfactor]
        have htpos : 0 < Real.log 2 := by linarith
        have h2mt : 0 < 2 - Real.log 2 := by linarith
        have h8mt : 0 < 8 - Real.log 2 := by linarith
        have hkpos : 0 < (k : ℝ) := by linarith
        have hprod1 : 0 < 2 * (k : ℝ) * (2 - Real.log 2) :=
          mul_pos (mul_pos (by norm_num) hkpos) h2mt
        positivity
      nlinarith

/-- The two-adic denominator lower bound at dyadic truncation levels.  This is
the permitted fallback form `(log R)^2/4 - c log R`, with the explicit constant
`c = 1`. -/
theorem truncatedSelbergDenominator_ge_log_sq_div_four_sub_log
    (x z k : ℕ) (hz : 2 ^ k ≤ z) (hk : 32 ≤ k) :
    (Real.log (2 ^ k : ℕ)) ^ 2 / 4 - Real.log (2 ^ k : ℕ) ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) := by
  rw [log_two_pow_nat k]
  have hS := sgHIccSum_two_pow_ge_quarter_log_sq_sub_log hk
  have hR1 : 1 ≤ 2 ^ k := by
    have hpos : 0 < 2 ^ k := by positivity
    omega
  have hden := sum_sgH_Icc_le_truncatedSelbergDenominator x z (2 ^ k) hz hR1
  exact hS.trans hden


end PsiQ2
