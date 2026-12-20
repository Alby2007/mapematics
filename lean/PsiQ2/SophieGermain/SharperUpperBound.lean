import PsiQ2.SophieGermain.Hyperbola
import PsiQ2.SophieGermain.SharpenedError
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A sharper explicit Sophie Germain upper bound

This file packages the hyperbola denominator estimate and the polylogarithmic
divisor-error estimate at a fixed dyadic power level.  The cutoff is deliberately
simple: `R = z = 2^⌊48/100 · log₂ x⌋`.  The final numerical constant is `40`,
with the explicit range `x ≥ 2^8192`.
-/

noncomputable section

open Nat hiding log
open Finset Real

namespace PsiQ2

/-- The truncated primorial divisor sum is bounded by the unrestricted
squarefree divisor sum, and hence by the sharpened polylogarithmic estimate. -/
theorem primorial_truncated_six_pow_sum_le (z R : ℕ) (hR : 1 ≤ R) :
    (∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (6 : ℝ) ^ d.primeFactors.card) ≤
      ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 := by
  classical
  let F : Finset ℕ := (primorial z).divisors.filter (fun d => d ≤ R ^ 2)
  let SF : Finset ℕ := (Finset.Icc 1 (R ^ 2)).filter Squarefree
  have hsub : F ⊆ SF := by
    intro d hd
    have hdF := Finset.mem_filter.mp hd
    have hdP : d ∣ primorial z := (Nat.mem_divisors.mp hdF.1).1
    have hdpos : 0 < d :=
      Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hdP)
    have hsq : Squarefree d :=
      Squarefree.squarefree_of_dvd hdP (squarefree_primorial z)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdF.2⟩, hsq⟩
  have hnonneg : ∀ d ∈ SF, d ∉ F →
      (0 : ℝ) ≤ (6 : ℝ) ^ d.primeFactors.card := by
    intro d hdSF hdF
    positivity
  have hextend :
      (∑ d ∈ F, (6 : ℝ) ^ d.primeFactors.card) ≤
        ∑ d ∈ SF, (6 : ℝ) ^ d.primeFactors.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hy : 1 ≤ R ^ 2 := by
    have hRpos : 0 < R := hR
    have hle : R ≤ R ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right R hRpos
    exact hR.trans hle
  exact hextend.trans (sum_squarefree_six_pow_primeFactors_card_le (R ^ 2) hy)

/-- The Sophie Germain truncated-optimal bound with the sharpened
polylogarithmic divisor error. -/
theorem piSG_le_truncated_optimal_sharpened_error (x z R : ℕ) (hR : 1 ≤ R) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) R +
      ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 := by
  have hparam := piSG_le_truncated_optimal_parametric x z R hR
  have herrsix := sgBoundingSieve_errSum_truncatedOptimal_le_six_pow_sum x z R hR
  have herrsum := primorial_truncated_six_pow_sum_le z R hR
  linarith

/-- A fixed dyadic cutoff at exponent `48/100` of the binary logarithm. -/
def sgFortyEightDyadic (x : ℕ) : ℕ :=
  2 ^ ((48 * Nat.log 2 x) / 100)

/-- The explicit input threshold for the sharpened bound. -/
def sgSharperX0 : ℕ := 2 ^ 8192

theorem sgFortyEightDyadic_pos (x : ℕ) : 0 < sgFortyEightDyadic x := by
  unfold sgFortyEightDyadic
  positivity

theorem sgFortyEightDyadic_ne_zero (x : ℕ) : sgFortyEightDyadic x ≠ 0 :=
  ne_of_gt (sgFortyEightDyadic_pos x)

theorem sgSharperX0_pos : 0 < sgSharperX0 := by
  unfold sgSharperX0
  positivity

theorem natLog_ge_8192_of_sgSharperX0_le {x : ℕ} (hx : sgSharperX0 ≤ x) :
    8192 ≤ Nat.log 2 x := by
  have hx0 : x ≠ 0 := by
    have hpos := sgSharperX0_pos
    omega
  have hx' : 2 ^ 8192 ≤ x := by
    change 2 ^ 8192 ≤ x at hx
    exact hx
  exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx'

theorem sgFortyEightDyadic_pow25_le_x_pow12 {x : ℕ} (hx0 : x ≠ 0) :
    sgFortyEightDyadic x ^ 25 ≤ x ^ 12 := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (48 * L) / 100
  have hk : k * 25 ≤ 12 * L := by
    dsimp [k]
    omega
  calc
    sgFortyEightDyadic x ^ 25 = (2 ^ k) ^ 25 := rfl
    _ = 2 ^ (k * 25) := by rw [← pow_mul]
    _ ≤ 2 ^ (12 * L) := Nat.pow_le_pow_right (by omega : 0 < 2) hk
    _ = (2 ^ L) ^ 12 := by
      calc
        2 ^ (12 * L) = 2 ^ (L * 12) := by congr 1; omega
        _ = (2 ^ L) ^ 12 := by rw [pow_mul]
    _ ≤ x ^ 12 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hx0) 12

theorem sgFortyEightDyadic_sq_le_x {x : ℕ} (hx0 : x ≠ 0) :
    sgFortyEightDyadic x ^ 2 ≤ x := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (48 * L) / 100
  have hk : 2 * k ≤ L := by
    dsimp [k]
    omega
  calc
    sgFortyEightDyadic x ^ 2 = (2 ^ k) ^ 2 := rfl
    _ = 2 ^ (k * 2) := by rw [← pow_mul]
    _ = 2 ^ (2 * k) := by congr 1; omega
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega : 0 < 2) hk
    _ ≤ x := Nat.pow_log_le_self 2 hx0

/-- A dyadic polynomial-versus-exponential estimate used to absorb the
polylogarithmic sieve error. -/
theorem pow175_le_two_pow_sub126_of_8192_le {n : ℕ} (hn : 8192 ≤ n) :
    n ^ 175 ≤ 2 ^ (n - 126) := by
  have hlin : ∀ j : ℕ, 13 ≤ j → 175 * (j + 1) + 126 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have h175 : 175 ≤ 2 ^ k := by
          have hbase : 175 ≤ 2 ^ 13 := by norm_num
          exact hbase.trans (Nat.pow_le_pow_right (by omega : 0 < 2) hk)
        calc
          175 * ((k + 1) + 1) + 126 = (175 * (k + 1) + 126) + 175 := by ring
          _ ≤ 2 ^ k + 175 := Nat.add_le_add_right ih 175
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h175 (2 ^ k)
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  let j : ℕ := Nat.log 2 n
  have hn0 : n ≠ 0 := by omega
  have hj13 : 13 ≤ j := by
    have hpow : 2 ^ 13 ≤ n := by
      calc
        2 ^ 13 = 8192 := by norm_num
        _ ≤ n := hn
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hn0).mpr hpow
  have hnlow : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
  have hnhigh : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have h1 : n ^ 175 ≤ (2 ^ (j + 1)) ^ 175 := by
    exact Nat.pow_le_pow_left hnhigh.le 175
  have h2 : (2 ^ (j + 1)) ^ 175 = 2 ^ (175 * (j + 1)) := by
    rw [← pow_mul]
    ring_nf
  have hexp : 175 * (j + 1) ≤ n - 126 := by
    have hsum := (hlin j hj13).trans hnlow
    omega
  have h3 : 2 ^ (175 * (j + 1)) ≤ 2 ^ (n - 126) := by
    exact Nat.pow_le_pow_right (by omega : 0 < 2) hexp
  exact h1.trans (h2.le.trans h3)

/-- A much easier dyadic estimate used for the additive sieve-height term. -/
theorem pow6_le_two_pow_pred_of_64_le {n : ℕ} (hn : 64 ≤ n) :
    n ^ 6 ≤ 2 ^ (n - 1) := by
  have hlin : ∀ j : ℕ, 6 ≤ j → 6 * (j + 1) + 1 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have h6 : 6 ≤ 2 ^ k := by
          have hbase : 6 ≤ 2 ^ 6 := by norm_num
          exact hbase.trans (Nat.pow_le_pow_right (by omega : 0 < 2) hk)
        calc
          6 * ((k + 1) + 1) + 1 = (6 * (k + 1) + 1) + 6 := by ring
          _ ≤ 2 ^ k + 6 := Nat.add_le_add_right ih 6
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h6 (2 ^ k)
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  let j : ℕ := Nat.log 2 n
  have hn0 : n ≠ 0 := by omega
  have hj6 : 6 ≤ j := by
    have hpow : 2 ^ 6 ≤ n := by
      calc
        2 ^ 6 = 64 := by norm_num
        _ ≤ n := hn
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hn0).mpr hpow
  have hnlow : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
  have hnhigh : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have h1 : n ^ 6 ≤ (2 ^ (j + 1)) ^ 6 := by
    exact Nat.pow_le_pow_left hnhigh.le 6
  have h2 : (2 ^ (j + 1)) ^ 6 = 2 ^ (6 * (j + 1)) := by
    rw [← pow_mul]
    ring_nf
  have hexp : 6 * (j + 1) ≤ n - 1 := by
    have hsum := (hlin j hj6).trans hnlow
    omega
  have h3 : 2 ^ (6 * (j + 1)) ≤ 2 ^ (n - 1) := by
    exact Nat.pow_le_pow_right (by omega : 0 < 2) hexp
  exact h1.trans (h2.le.trans h3)

theorem log_two_lt_one : Real.log 2 < 1 := by
  have hloglt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
  rwa [Real.log_exp] at hloglt

/-- A crude integer upper bound for `log x`, sufficient for all subsequent
polynomial-versus-exponential comparisons. -/
theorem log_x_lt_natLog_succ (x : ℕ) (hx0 : x ≠ 0) :
    Real.log x < ((Nat.log 2 x + 1 : ℕ) : ℝ) := by
  let L : ℕ := Nat.log 2 x
  have huppernat : x < 2 ^ (L + 1) := by
    dsimp [L]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hupperreal : (x : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by
    exact_mod_cast huppernat
  have hxpos : 0 < (x : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
  have hloglt : Real.log x < Real.log (((2 ^ (L + 1) : ℕ) : ℝ)) :=
    Real.log_lt_log hxpos hupperreal
  have hpowcast : ((2 ^ (L + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) := by norm_cast
  rw [hpowcast, Real.log_pow] at hloglt
  have hnpos : 0 < ((L + 1 : ℕ) : ℝ) := by positivity
  have hlog2lt := log_two_lt_one
  nlinarith

/-- The key logarithmic absorption estimate: at the explicit threshold,
`x` dominates `2^125 (log x)^175`. -/
theorem two_pow125_mul_log_pow175_le_x {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (2 : ℝ) ^ 125 * (Real.log x) ^ 175 ≤ (x : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let n : ℕ := L + 1
  have hx0 : x ≠ 0 := by
    have hpos := sgSharperX0_pos
    omega
  have hL : 8192 ≤ L := by
    dsimp [L]
    exact natLog_ge_8192_of_sgSharperX0_le hx
  have hn : 8192 ≤ n := by
    dsimp [n]
    omega
  have hnpownat := pow175_le_two_pow_sub126_of_8192_le hn
  have hnpow : (n : ℝ) ^ 175 ≤ (2 : ℝ) ^ (n - 126) := by
    exact_mod_cast hnpownat
  have hloglt : Real.log x < (n : ℝ) := by
    have h := log_x_lt_natLog_succ x hx0
    dsimp [n, L]
    exact h
  have hxgt1 : (1 : ℝ) < x := by
    have h2x : (2 : ℝ) ≤ x := by
      have hnat : 2 ≤ x := by
        have htwox0 : 2 ≤ sgSharperX0 := by
          unfold sgSharperX0
          exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 8192)
        exact htwox0.trans hx
      exact_mod_cast hnat
    linarith
  have hlogxnonneg : 0 ≤ Real.log x := (Real.log_pos hxgt1).le
  have hlogpow : (Real.log x) ^ 175 ≤ (n : ℝ) ^ 175 :=
    pow_le_pow_left₀ hlogxnonneg hloglt.le 175
  have hscaled : (2 : ℝ) ^ 125 * (Real.log x) ^ 175 ≤
      (2 : ℝ) ^ 125 * (2 : ℝ) ^ (n - 126) := by
    exact mul_le_mul_of_nonneg_left (hlogpow.trans hnpow) (by positivity)
  have hcombine : (2 : ℝ) ^ 125 * (2 : ℝ) ^ (n - 126) =
      (2 : ℝ) ^ L := by
    rw [← pow_add]
    have hexp : 125 + (n - 126) = L := by
      dsimp [n]
      omega
    rw [hexp]
  have hxlower : (2 : ℝ) ^ L ≤ (x : ℝ) := by
    have hnat : 2 ^ L ≤ x := by
      dsimp [L]
      exact Nat.pow_log_le_self 2 hx0
    exact_mod_cast hnat
  exact hscaled.trans (hcombine.le.trans hxlower)

/-- At the fixed dyadic cutoff, `(log x)^2` is bounded by the cutoff itself. -/
theorem sq_log_x_le_sgFortyEightDyadic {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (Real.log x) ^ 2 ≤ (sgFortyEightDyadic x : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let n : ℕ := L + 1
  let k : ℕ := (48 * L) / 100
  have hx0 : x ≠ 0 := by
    have hpos := sgSharperX0_pos
    omega
  have hL : 8192 ≤ L := by
    dsimp [L]
    exact natLog_ge_8192_of_sgSharperX0_le hx
  have hn64 : 64 ≤ n := by
    dsimp [n]
    omega
  have hnpow6 : n ^ 6 ≤ 2 ^ L := by
    have h := pow6_le_two_pow_pred_of_64_le hn64
    dsimp [n] at h
    simpa using h
  have hk3 : L ≤ 3 * k := by
    dsimp [k]
    omega
  have hcube : (n ^ 2) ^ 3 ≤ (2 ^ k) ^ 3 := by
    calc
      (n ^ 2) ^ 3 = n ^ 6 := by ring
      _ ≤ 2 ^ L := hnpow6
      _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      _ = (2 ^ k) ^ 3 := by
        calc
          2 ^ (3 * k) = 2 ^ (k * 3) := by congr 1; omega
          _ = (2 ^ k) ^ 3 := by rw [pow_mul]
  have hnsq_le : n ^ 2 ≤ 2 ^ k := by
    by_contra hnot
    have hlt : 2 ^ k < n ^ 2 := Nat.lt_of_not_ge hnot
    have hcubelt : (2 ^ k) ^ 3 < (n ^ 2) ^ 3 :=
      Nat.pow_lt_pow_left hlt (by norm_num : 3 ≠ 0)
    exact not_lt_of_ge hcube hcubelt
  have hloglt : Real.log x < (n : ℝ) := by
    have h := log_x_lt_natLog_succ x hx0
    dsimp [n, L]
    exact h
  have hxgt1 : (1 : ℝ) < x := by
    have h2x : (2 : ℝ) ≤ x := by
      have hnat : 2 ≤ x := by
        have htwox0 : 2 ≤ sgSharperX0 := by
          unfold sgSharperX0
          exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 8192)
        exact htwox0.trans hx
      exact_mod_cast hnat
    linarith
  have hlogxnonneg : 0 ≤ Real.log x := (Real.log_pos hxgt1).le
  have hlogsqn : (Real.log x) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlogxnonneg hloglt.le 2
  have hnsqreal : (n : ℝ) ^ 2 ≤ (sgFortyEightDyadic x : ℝ) := by
    have hnat : n ^ 2 ≤ sgFortyEightDyadic x := by
      change n ^ 2 ≤ 2 ^ k
      exact hnsq_le
    exact_mod_cast hnat
  exact hlogsqn.trans hnsqreal

/-- The additive sieve-height term is negligible on the final scale. -/
theorem sgFortyEightDyadic_add_one_le_two_mul_x_div_log_sq
    {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (sgFortyEightDyadic x + 1 : ℝ) ≤
      2 * (x : ℝ) / (Real.log x) ^ 2 := by
  let R : ℕ := sgFortyEightDyadic x
  have hx0 : x ≠ 0 := by
    have hpos := sgSharperX0_pos
    omega
  have hRsqnat : R ^ 2 ≤ x := by
    dsimp [R]
    exact sgFortyEightDyadic_sq_le_x hx0
  have hRsqreal : (R : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast hRsqnat
  have hRposnat : 0 < R := by
    dsimp [R]
    exact sgFortyEightDyadic_pos x
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast hRposnat
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hlogsqR := sq_log_x_le_sgFortyEightDyadic hx
  change (Real.log x) ^ 2 ≤ (R : ℝ) at hlogsqR
  have hxgt1 : (1 : ℝ) < x := by
    have h2x : (2 : ℝ) ≤ x := by
      have hnat : 2 ≤ x := by
        have htwox0 : 2 ≤ sgSharperX0 := by
          unfold sgSharperX0
          exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 8192)
        exact htwox0.trans hx
      exact_mod_cast hnat
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos hxgt1
  have hlogsqpos : 0 < (Real.log x) ^ 2 := pow_pos hlogxpos 2
  have hRmul : (R : ℝ) * (R : ℝ) ≤ (x : ℝ) := by
    simpa [pow_two] using hRsqreal
  have hRle_xdivR : (R : ℝ) ≤ (x : ℝ) / (R : ℝ) :=
    (le_div_iff₀ hRpos).mpr hRmul
  have hdivmono : (x : ℝ) / (R : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 2 :=
    div_le_div_of_nonneg_left hxnonneg hlogsqpos hlogsqR
  have hRscale : (R : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 2 :=
    hRle_xdivR.trans hdivmono
  have honeR : (1 : ℝ) ≤ (R : ℝ) := by
    have hR1nat : 1 ≤ R := Nat.succ_le_of_lt (sgFortyEightDyadic_pos x)
    exact_mod_cast hR1nat
  calc
    (sgFortyEightDyadic x + 1 : ℝ) = (R : ℝ) + 1 := rfl
    _ ≤ 2 * (R : ℝ) := by
      calc
        (R : ℝ) + 1 ≤ (R : ℝ) + (R : ℝ) := add_le_add_right honeR (R : ℝ)
        _ = 2 * (R : ℝ) := by ring
    _ ≤ 2 * ((x : ℝ) / (Real.log x) ^ 2) :=
      mul_le_mul_of_nonneg_left hRscale (by norm_num)
    _ = 2 * (x : ℝ) / (Real.log x) ^ 2 := by ring

theorem two_le_x_of_sgSharperX0_le {x : ℕ} (hx : sgSharperX0 ≤ x) : 2 ≤ x := by
  have htwox0 : 2 ≤ sgSharperX0 := by
    unfold sgSharperX0
    exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 8192)
  exact htwox0.trans hx

theorem one_lt_real_x_of_sgSharperX0_le {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (1 : ℝ) < x := by
  have h2x : (2 : ℝ) ≤ x := by
    exact_mod_cast two_le_x_of_sgSharperX0_le hx
  linarith

theorem one_le_log_x_of_sgSharperX0_le {x : ℕ} (hx : sgSharperX0 ≤ x) :
    1 ≤ Real.log x := by
  have h3x : (3 : ℝ) ≤ x := by
    have h3x0 : 3 ≤ sgSharperX0 := by
      unfold sgSharperX0
      have hpow : 2 ^ 2 ≤ 2 ^ 8192 :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ 8192)
      omega
    have hnat : 3 ≤ x := h3x0.trans hx
    exact_mod_cast hnat
  have hone3 : 1 ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    rwa [Real.log_exp] at h
  have h3log : Real.log 3 ≤ Real.log x :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3x
  exact hone3.trans h3log

/-- The sharpened divisor error is negligible on the final scale. -/
theorem sgFortyEightDyadic_error_le_x_div_log_sq
    {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (((sgFortyEightDyadic x) ^ 2 : ℕ) : ℝ) *
        (Real.log (((sgFortyEightDyadic x) ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
      (x : ℝ) / (Real.log x) ^ 2 := by
  let R : ℕ := sgFortyEightDyadic x
  have hx0 : x ≠ 0 := by
    have hpos := sgSharperX0_pos
    omega
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hxgt1 := one_lt_real_x_of_sgSharperX0_le hx
  have hlogxpos : 0 < Real.log x := Real.log_pos hxgt1
  have hlogxge1 := one_le_log_x_of_sgSharperX0_le hx
  have hlogsqpos : 0 < (Real.log x) ^ 2 := pow_pos hlogxpos 2
  have hRsqnat : R ^ 2 ≤ x := by
    dsimp [R]
    exact sgFortyEightDyadic_sq_le_x hx0
  have hRsqrealcast : ((R ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hRsqnat
  have hR2cast : ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by norm_cast
  have hR2pos : 0 < ((R ^ 2 : ℕ) : ℝ) := by
    have hRposnat : 0 < R := by
      dsimp [R]
      exact sgFortyEightDyadic_pos x
    have hR2posnat : 0 < R ^ 2 := by
      rw [pow_two]
      exact Nat.mul_pos hRposnat hRposnat
    exact_mod_cast hR2posnat
  have hlogR2le : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ Real.log x :=
    Real.log_le_log hR2pos hRsqrealcast
  have hAineq : Real.log ((R ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * Real.log x := by
    linarith
  have hR2one : (1 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by
    have hnat : 1 ≤ R ^ 2 := by
      have hRpos : 0 < R := by
        dsimp [R]
        exact sgFortyEightDyadic_pos x
      have hle : R ≤ R ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right R hRpos
      exact (Nat.succ_le_of_lt hRpos).trans hle
    exact_mod_cast hnat
  have hA0 : 0 ≤ Real.log ((R ^ 2 : ℕ) : ℝ) + 1 := by
    have hlognonneg : 0 ≤ Real.log ((R ^ 2 : ℕ) : ℝ) :=
      Real.log_nonneg hR2one
    linarith
  have hB0 : 0 ≤ 2 * Real.log x := by positivity
  have hApow : (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
      (2 * Real.log x) ^ 5 :=
    pow_le_pow_left₀ hA0 hAineq 5
  have herror32 : ((R ^ 2 : ℕ) : ℝ) *
        (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
      32 * (R : ℝ) ^ 2 * (Real.log x) ^ 5 := by
    calc
      ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5
          = (R : ℝ) ^ 2 * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 := by
            rw [hR2cast]
      _ ≤ (R : ℝ) ^ 2 * (2 * Real.log x) ^ 5 := by
            have hR2nonneg : 0 ≤ (R : ℝ) ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left hApow hR2nonneg
      _ = 32 * (R : ℝ) ^ 2 * (Real.log x) ^ 5 := by ring
  have hR25nat : R ^ 25 ≤ x ^ 12 := by
    dsimp [R]
    exact sgFortyEightDyadic_pow25_le_x_pow12 hx0
  have hR50nat : R ^ 50 ≤ x ^ 24 := by
    calc
      R ^ 50 = (R ^ 25) ^ 2 := by ring
      _ ≤ (x ^ 12) ^ 2 := Nat.pow_le_pow_left hR25nat 2
      _ = x ^ 24 := by ring
  have hR50real : (R : ℝ) ^ 50 ≤ (x : ℝ) ^ 24 := by exact_mod_cast hR50nat
  have hlogabs := two_pow125_mul_log_pow175_le_x hx
  have hfactormul : (R : ℝ) ^ 50 * ((2 : ℝ) ^ 125 * (Real.log x) ^ 175) ≤
      (x : ℝ) ^ 25 := by
    calc
      (R : ℝ) ^ 50 * ((2 : ℝ) ^ 125 * (Real.log x) ^ 175)
        ≤ (x : ℝ) ^ 24 * (x : ℝ) :=
          mul_le_mul hR50real hlogabs (by positivity) (by positivity)
      _ = (x : ℝ) ^ 25 := by ring
  have halg : (32 * (R : ℝ) ^ 2 * (Real.log x) ^ 7) ^ 25 =
      (R : ℝ) ^ 50 * ((2 : ℝ) ^ 125 * (Real.log x) ^ 175) := by ring
  have hbasepow : (32 * (R : ℝ) ^ 2 * (Real.log x) ^ 7) ^ 25 ≤
      (x : ℝ) ^ 25 := by
    rw [halg]
    exact hfactormul
  have hbase_nonneg : 0 ≤ 32 * (R : ℝ) ^ 2 * (Real.log x) ^ 7 := by positivity
  have hbase : 32 * (R : ℝ) ^ 2 * (Real.log x) ^ 7 ≤ (x : ℝ) :=
    (pow_le_pow_iff_left₀ hbase_nonneg hxnonneg (by norm_num : 25 ≠ 0)).mp hbasepow
  have hscaled : ((R ^ 2 : ℕ) : ℝ) *
        (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 * (Real.log x) ^ 2 ≤
      (x : ℝ) := by
    calc
      ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 *
          (Real.log x) ^ 2
        ≤ (32 * (R : ℝ) ^ 2 * (Real.log x) ^ 5) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_right herror32 (by positivity)
      _ = 32 * (R : ℝ) ^ 2 * (Real.log x) ^ 7 := by ring
      _ ≤ (x : ℝ) := hbase
  have htargetR : ((R ^ 2 : ℕ) : ℝ) *
        (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
      (x : ℝ) / (Real.log x) ^ 2 :=
    (le_div_iff₀ hlogsqpos).mpr hscaled
  change ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
    (x : ℝ) / (Real.log x) ^ 2
  exact htargetR

theorem log_sgFortyEightDyadic (x : ℕ) :
    Real.log (sgFortyEightDyadic x : ℝ) =
      (((48 * Nat.log 2 x) / 100 : ℕ) : ℝ) * Real.log 2 := by
  unfold sgFortyEightDyadic
  have hcast : ((2 ^ ((48 * Nat.log 2 x) / 100) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((48 * Nat.log 2 x) / 100) := by norm_cast
  rw [hcast, Real.log_pow]

/-- The sharper upper bound for `log x` before replacing `log 2` by `1`. -/
theorem log_x_lt_natLog_succ_mul_log_two (x : ℕ) (hx0 : x ≠ 0) :
    Real.log x < ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log 2 := by
  let L : ℕ := Nat.log 2 x
  have huppernat : x < 2 ^ (L + 1) := by
    dsimp [L]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hupperreal : (x : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by
    exact_mod_cast huppernat
  have hxpos : 0 < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
  have hloglt : Real.log x < Real.log (((2 ^ (L + 1) : ℕ) : ℝ)) :=
    Real.log_lt_log hxpos hupperreal
  have hpowcast : ((2 ^ (L + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) := by norm_cast
  rw [hpowcast, Real.log_pow] at hloglt
  exact hloglt

/-- The fixed dyadic logarithm is asymptotic to `48/100` of `log x`; at the
explicit threshold it is already bounded below by the slightly smaller ratio
`19/40`. -/
theorem nineteen_forty_log_x_le_log_sgFortyEightDyadic
    {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (19 / 40 : ℝ) * Real.log x ≤ Real.log (sgFortyEightDyadic x : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (48 * L) / 100
  have hx0 : x ≠ 0 := by
    have hpos := sgSharperX0_pos
    omega
  have hL : 8192 ≤ L := by
    dsimp [L]
    exact natLog_ge_8192_of_sgSharperX0_le hx
  have hnat : 19 * (L + 1) ≤ 40 * k := by
    dsimp [k]
    omega
  have hcast : (19 : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ 40 * (k : ℝ) := by
    exact_mod_cast hnat
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul := mul_le_mul_of_nonneg_right hcast hlog2pos.le
  have hscaled : (19 / 40 : ℝ) * (((L + 1 : ℕ) : ℝ) * Real.log 2) ≤
      (k : ℝ) * Real.log 2 := by
    calc
      (19 / 40 : ℝ) * (((L + 1 : ℕ) : ℝ) * Real.log 2)
          = (((19 : ℝ) * ((L + 1 : ℕ) : ℝ)) * Real.log 2) / 40 := by ring
      _ ≤ ((40 : ℝ) * (k : ℝ)) * Real.log 2 / 40 :=
          div_le_div_of_nonneg_right hmul (by norm_num)
      _ = (k : ℝ) * Real.log 2 := by
          field_simp
  have hupper := log_x_lt_natLog_succ_mul_log_two x hx0
  have hstrict : (19 / 40 : ℝ) * Real.log x <
      (19 / 40 : ℝ) * (((L + 1 : ℕ) : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hupper (by norm_num)
  have hfinal : (19 / 40 : ℝ) * Real.log x ≤ (k : ℝ) * Real.log 2 :=
    hstrict.le.trans hscaled
  rw [log_sgFortyEightDyadic]
  dsimp [k] at hfinal
  exact hfinal

/-- A positive lower bound for the logarithm of the fixed dyadic cutoff at the
explicit input threshold. -/
theorem log_sgFortyEightDyadic_ge_2594 {x : ℕ} (hx : sgSharperX0 ≤ x) :
    2594 ≤ Real.log (sgFortyEightDyadic x : ℝ) := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (48 * L) / 100
  have hL : 8192 ≤ L := by
    dsimp [L]
    exact natLog_ge_8192_of_sgSharperX0_le hx
  have hk : 3743 ≤ k := by
    dsimp [k]
    omega
  have hkreal : (3743 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2gt := Real.log_two_gt_d9
  have h1 : (3743 : ℝ) * (0.6931471803 : ℝ) ≤ 3743 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2gt.le (by norm_num)
  have h2 : (3743 : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hkreal hlog2pos.le
  have hnum : (2594 : ℝ) ≤ 3743 * (0.6931471803 : ℝ) := by norm_num
  have hfinal : 2594 ≤ (k : ℝ) * Real.log 2 := hnum.trans (h1.trans h2)
  rw [log_sgFortyEightDyadic]
  dsimp [k] at hfinal
  exact hfinal

/-- Absorption of the explicit hyperbola lower-order terms at the cost of
changing the leading constant from `1/8` to `10/81`. -/
theorem truncatedSelbergDenominator_ge_ten_div_eightyone_log_sq
    (x z R : ℕ) (hz : R ≤ z) (hR : 256 ≤ R)
    (hlog : 2594 ≤ Real.log R) :
    (10 / 81 : ℝ) * (Real.log R) ^ 2 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  have hbase := truncatedSelbergDenominator_ge_hyperbola_log_sq x z R hz hR
  have hquad : (10 / 81 : ℝ) * (Real.log R) ^ 2 ≤
      (Real.log R) ^ 2 / 8 - 4 * Real.log R - 7 := by
    nlinarith [sq_nonneg ((Real.log R) - 2594)]
  exact hquad.trans hbase

private theorem div_le_eightyone_tenths_of_denominator {x D L : ℝ} (hx : 0 ≤ x)
    (hL : 0 < L) (hDineq : (10 / 81 : ℝ) * L ^ 2 ≤ D) :
    x / D ≤ (81 / 10 : ℝ) * x / L ^ 2 := by
  have hsmallpos : 0 < (10 / 81 : ℝ) * L ^ 2 := by positivity
  have h := div_le_div_of_nonneg_left hx hsmallpos hDineq
  calc
    x / D ≤ x / ((10 / 81 : ℝ) * L ^ 2) := h
    _ = (81 / 10 : ℝ) * x / L ^ 2 := by
      field_simp [ne_of_gt hL]

private theorem eightyone_tenths_ratio_le {x lr lx : ℝ} (hx : 0 ≤ x)
    (hlx : 0 < lx) (hrel : (19 / 40 : ℝ) * lx ≤ lr) :
    (81 / 10 : ℝ) * x / lr ^ 2 ≤ (12960 / 361 : ℝ) * x / lx ^ 2 := by
  have hsmallpos : 0 < ((19 / 40 : ℝ) * lx) ^ 2 := by positivity
  have hden : ((19 / 40 : ℝ) * lx) ^ 2 ≤ lr ^ 2 := by
    have h0 : 0 ≤ (19 / 40 : ℝ) * lx := by positivity
    exact pow_le_pow_left₀ h0 hrel 2
  have h := div_le_div_of_nonneg_left (show 0 ≤ (81 / 10 : ℝ) * x by positivity)
    hsmallpos hden
  calc
    (81 / 10 : ℝ) * x / lr ^ 2 ≤
        ((81 / 10 : ℝ) * x) / (((19 / 40 : ℝ) * lx) ^ 2) := h
    _ = (12960 / 361 : ℝ) * x / lx ^ 2 := by
      field_simp [ne_of_gt hlx]
      ring

theorem sgFortyEightDyadic_256_le {x : ℕ} (hx : sgSharperX0 ≤ x) :
    256 ≤ sgFortyEightDyadic x := by
  let L : ℕ := Nat.log 2 x
  let k : ℕ := (48 * L) / 100
  have hL : 8192 ≤ L := by
    dsimp [L]
    exact natLog_ge_8192_of_sgSharperX0_le hx
  have hk11 : 11 ≤ k := by
    dsimp [k]
    omega
  have hpow : (2 : ℕ) ^ 11 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hk11
  have hnum : 256 ≤ (2 : ℕ) ^ 11 := by norm_num
  change 256 ≤ 2 ^ k
  exact hnum.trans hpow

/-- The main Selberg term at the fixed dyadic cutoff. -/
theorem sgFortyEightDyadic_main_term_le {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (x : ℝ) / truncatedSelbergDenominator
        (sgBoundingSieve x (sgFortyEightDyadic x)) (sgFortyEightDyadic x) ≤
      (12960 / 361 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 := by
  let R : ℕ := sgFortyEightDyadic x
  have hR256 : 256 ≤ R := by
    dsimp [R]
    exact sgFortyEightDyadic_256_le hx
  have hlogR := log_sgFortyEightDyadic_ge_2594 hx
  change 2594 ≤ Real.log (R : ℝ) at hlogR
  have hDlow := truncatedSelbergDenominator_ge_ten_div_eightyone_log_sq
    x R R le_rfl hR256 hlogR
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hRgt1nat : 1 < R := by omega
  have hRgt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hRgt1nat
  have hlRpos : 0 < Real.log (R : ℝ) := Real.log_pos hRgt1
  have hmaina := div_le_eightyone_tenths_of_denominator hxnonneg hlRpos hDlow
  have hlxpos : 0 < Real.log x :=
    Real.log_pos (one_lt_real_x_of_sgSharperX0_le hx)
  have hrel := nineteen_forty_log_x_le_log_sgFortyEightDyadic hx
  change (19 / 40 : ℝ) * Real.log x ≤ Real.log (R : ℝ) at hrel
  have hmainb := eightyone_tenths_ratio_le hxnonneg hlxpos hrel
  change (x : ℝ) /
      truncatedSelbergDenominator (sgBoundingSieve x R) R ≤
    (12960 / 361 : ℝ) * (x : ℝ) / (Real.log x) ^ 2
  exact hmaina.trans hmainb

/-- The sharpened unconditional Sophie Germain upper bound at the fixed
dyadic cutoff `R = z = 2^⌊(48/100) log₂ x⌋`. -/
theorem piSG_le_forty_of_sgSharperX0_le {x : ℕ} (hx : sgSharperX0 ≤ x) :
    (piSG x : ℝ) ≤ 40 * x / (Real.log x) ^ 2 := by
  let R : ℕ := sgFortyEightDyadic x
  have hR1 : 1 ≤ R := by
    have hRpos : 0 < R := by
      dsimp [R]
      exact sgFortyEightDyadic_pos x
    exact Nat.succ_le_of_lt hRpos
  have hbase := piSG_le_truncated_optimal_sharpened_error x R R hR1
  have hmain := sgFortyEightDyadic_main_term_le hx
  change (x : ℝ) /
      truncatedSelbergDenominator (sgBoundingSieve x R) R ≤
    (12960 / 361 : ℝ) * (x : ℝ) / (Real.log x) ^ 2 at hmain
  rw [mul_div_assoc] at hmain
  have hheight := sgFortyEightDyadic_add_one_le_two_mul_x_div_log_sq hx
  change (R + 1 : ℝ) ≤ 2 * (x : ℝ) / (Real.log x) ^ 2 at hheight
  rw [mul_div_assoc] at hheight
  have herror := sgFortyEightDyadic_error_le_x_div_log_sq hx
  change ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
    (x : ℝ) / (Real.log x) ^ 2 at herror
  have hmainheight :
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R +
          (R + 1 : ℝ) ≤
        ((12960 / 361 : ℝ) + 2) * ((x : ℝ) / (Real.log x) ^ 2) := by
    calc
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R +
            (R + 1 : ℝ)
        ≤ (12960 / 361 : ℝ) * ((x : ℝ) / (Real.log x) ^ 2) +
            2 * ((x : ℝ) / (Real.log x) ^ 2) :=
          add_le_add hmain hheight
      _ = ((12960 / 361 : ℝ) + 2) * ((x : ℝ) / (Real.log x) ^ 2) := by ring
  have htotal :
      (R + 1 : ℝ) +
          (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R +
        ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 ≤
        ((12960 / 361 : ℝ) + 3) * ((x : ℝ) / (Real.log x) ^ 2) := by
    calc
      (R + 1 : ℝ) +
            (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R +
          ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5
          = ((x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R +
              (R + 1 : ℝ)) +
            ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 := by ring
      _ ≤ ((12960 / 361 : ℝ) + 2) * ((x : ℝ) / (Real.log x) ^ 2) +
            ((R ^ 2 : ℕ) : ℝ) * (Real.log ((R ^ 2 : ℕ) : ℝ) + 1) ^ 5 :=
          add_le_add hmainheight le_rfl
      _ ≤ ((12960 / 361 : ℝ) + 2) * ((x : ℝ) / (Real.log x) ^ 2) +
            (x : ℝ) / (Real.log x) ^ 2 :=
          add_le_add le_rfl herror
      _ = ((12960 / 361 : ℝ) + 3) * ((x : ℝ) / (Real.log x) ^ 2) := by ring
  have hsum : (piSG x : ℝ) ≤
      ((12960 / 361 : ℝ) + 3) * ((x : ℝ) / (Real.log x) ^ 2) :=
    hbase.trans htotal
  have hcoef : ((12960 / 361 : ℝ) + 3) ≤ 40 := by norm_num
  have hscalenonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have hscale := mul_le_mul_of_nonneg_right hcoef hscalenonneg
  rw [mul_div_assoc]
  exact hsum.trans hscale

/-- Existential form of the sharpened explicit upper bound. -/
theorem piSG_le_forty : ∃ x₀ : ℕ, ∀ x ≥ x₀,
    (piSG x : ℝ) ≤ 40 * x / (Real.log x) ^ 2 := by
  exact ⟨sgSharperX0, fun x hx => piSG_le_forty_of_sgSharperX0_le hx⟩

end PsiQ2
