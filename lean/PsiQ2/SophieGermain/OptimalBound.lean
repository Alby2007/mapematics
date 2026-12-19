import PsiQ2.SophieGermain.SelbergOptimal
import PsiQ2.SophieGermain.Remainder

/-!
# Parametric Sophie Germain Selberg bounds

This file instantiates the exact finite truncated Selberg optimizer for the
Sophie Germain polynomial sieve.  The resulting upper bound is completely
unconditional but still parametric: it contains the finite Selberg denominator
and an error sum.  Later analytic work must estimate those two finite objects.
-/

noncomputable section
namespace PsiQ2

open Finset
open scoped ArithmeticFunction.Moebius

theorem card_divisors_eq_two_pow_primeFactors_card_of_squarefree {d : ℕ}
    (hsq : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := hsq.ne_zero
  rw [Nat.card_divisors hd0, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpp hpd]

theorem abs_lambdaSquared_le_card_divisors_sq (w : ℕ → ℝ)
    (hw : ∀ d, |w d| ≤ 1) (d : ℕ) :
    |(BoundingSieve.lambdaSquared w) d| ≤ (d.divisors.card : ℝ) ^ 2 := by
  unfold BoundingSieve.lambdaSquared
  calc
    |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        if d = Nat.lcm d1 d2 then w d1 * w d2 else 0|
      ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
        refine Finset.sum_le_sum fun d1 hd1 => ?_
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d1 hd1 => ?_
        refine Finset.sum_le_sum fun d2 hd2 => ?_
        by_cases h : d = Nat.lcm d1 d2
        · rw [ite_eq_left h, abs_mul]
          simpa using mul_le_mul (hw d1) (hw d2) (abs_nonneg _) zero_le_one
        · simp [h]
    _ = (d.divisors.card : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, pow_two]

theorem abs_lambdaSquared_le_four_pow_primeFactors_card_of_squarefree
    (w : ℕ → ℝ) (hw : ∀ d, |w d| ≤ 1) {d : ℕ} (hsq : Squarefree d) :
    |(BoundingSieve.lambdaSquared w) d| ≤ (4 : ℝ) ^ d.primeFactors.card := by
  have h := abs_lambdaSquared_le_card_divisors_sq w hw d
  rw [card_divisors_eq_two_pow_primeFactors_card_of_squarefree hsq] at h
  calc
    |(BoundingSieve.lambdaSquared w) d| ≤ ((2 ^ d.primeFactors.card : ℕ) : ℝ) ^ 2 := h
    _ = (4 : ℝ) ^ d.primeFactors.card := by
      norm_num
      rw [← pow_mul]
      have h4 : (4 : ℝ) ^ d.primeFactors.card = (2 : ℝ) ^ (2 * d.primeFactors.card) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
      rw [h4, mul_comm d.primeFactors.card 2]

theorem lambdaSquared_eq_zero_of_sq_lt (w : ℕ → ℝ) (R d : ℕ)
    (hsupp : ∀ e, R < e → w e = 0) (hd : R ^ 2 < d) :
    (BoundingSieve.lambdaSquared w) d = 0 := by
  unfold BoundingSieve.lambdaSquared
  refine Finset.sum_eq_zero fun d1 hd1 => ?_
  refine Finset.sum_eq_zero fun d2 hd2 => ?_
  by_cases h : d = Nat.lcm d1 d2
  · have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd1).1 hdpos
    have hd2pos : 0 < d2 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd2).1 hdpos
    have hlcmlt : d ≤ d1 * d2 := by
      rw [h]
      exact Nat.le_of_dvd (mul_pos hd1pos hd2pos)
        (Nat.lcm_dvd (Nat.dvd_mul_right d1 d2) (Nat.dvd_mul_left d2 d1))
    by_cases h1 : R < d1
    · simp [h, hsupp d1 h1]
    · have hd1le : d1 ≤ R := not_lt.mp h1
      by_cases h2 : R < d2
      · simp [h, hsupp d2 h2]
      · have hd2le : d2 ≤ R := not_lt.mp h2
        have hprod : d1 * d2 ≤ R ^ 2 := by
          exact pow_two R ▸ Nat.mul_le_mul hd1le hd2le
        have : d ≤ R ^ 2 := hlcmlt.trans hprod
        omega
  · simp [h]

/-- The exact finite truncated-optimal Selberg upper bound for Sophie Germain
primes.  This is a parametric finite statement, not yet an asymptotic upper
bound. -/
theorem piSG_le_truncated_optimal_parametric (x z R : ℕ) (hR : 1 ≤ R) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) R +
      (sgBoundingSieve x z).errSum
        (BoundingSieve.lambdaSquared
          (truncatedSelbergOptimalLambda (sgBoundingSieve x z) R)) := by
  let S : BoundingSieve := sgBoundingSieve x z
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hw : w 1 = 1 := truncatedSelbergOptimalLambda_one S hR
  have hbase := piSG_le_lambdaSquared_main_err x z w hw
  have hmain := mainSum_truncatedSelbergOptimalLambda S hR
  change (piSG x : ℝ) ≤ (z + 1 : ℝ) +
    (x : ℝ) / truncatedSelbergDenominator S R +
    S.errSum (BoundingSieve.lambdaSquared w) at *
  rw [hmain] at hbase
  have hmass : (sgBoundingSieve x z).totalMass * (1 / truncatedSelbergDenominator S R) =
      (x : ℝ) / truncatedSelbergDenominator S R := by
    have htot : (sgBoundingSieve x z).totalMass = (x : ℝ) := rfl
    rw [htot]
    ring
  change (piSG x : ℝ) ≤ (z + 1 : ℝ) +
    (sgBoundingSieve x z).totalMass * (1 / truncatedSelbergDenominator S R) +
    S.errSum (BoundingSieve.lambdaSquared w) at hbase
  rw [hmass] at hbase
  exact hbase

theorem truncatedSelbergOptimalLambda_eq_zero_of_lt {S : BoundingSieve} {R d : ℕ}
    (hd : R < d) :
    truncatedSelbergOptimalLambda S R d = 0 := by
  by_contra hne
  have hsupport := truncatedSelbergOptimalLambda_support hne
  omega

/-- The error sum for the truncated optimal weights is bounded by a finite
`8^ω(d)` divisor sum.  The cutoff in the sum is the square of the weight
cutoff. -/

theorem sgBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum
    (x z R : ℕ) (hR : 1 ≤ R) :
    (sgBoundingSieve x z).errSum
        (BoundingSieve.lambdaSquared
          (truncatedSelbergOptimalLambda (sgBoundingSieve x z) R)) ≤
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (8 : ℝ) ^ d.primeFactors.card := by
  let S : BoundingSieve := sgBoundingSieve x z
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hwabs : ∀ d, |w d| ≤ 1 := fun d =>
    abs_truncatedSelbergOptimalLambda_le_one S hR (d := d)
  have hstart := sgBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card x z w
  have hsupp : ∀ e, R < e → w e = 0 := fun e he =>
    truncatedSelbergOptimalLambda_eq_zero_of_lt (S := S) he
  have hfiltereq :
      (∑ d ∈ (primorial z).divisors,
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card) =
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := by
    symm
    apply Finset.sum_subset
    · intro d hd
      exact (Finset.mem_filter.mp hd).1
    · intro d hdP hdnot
      have hdle : ¬ d ≤ R ^ 2 := by
        intro hle
        exact hdnot (Finset.mem_filter.mpr ⟨hdP, hle⟩)
      have hdgt : R ^ 2 < d := not_le.mp hdle
      have hzero : (BoundingSieve.lambdaSquared w) d = 0 :=
        lambdaSquared_eq_zero_of_sq_lt w R d hsupp hdgt
      simp [hzero]
  have hpoint :
      (∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card) ≤
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (8 : ℝ) ^ d.primeFactors.card := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdP : d ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hsq : Squarefree d :=
      Squarefree.squarefree_of_dvd hdP (squarefree_primorial z)
    have hcoeff := abs_lambdaSquared_le_four_pow_primeFactors_card_of_squarefree w hwabs hsq
    calc
      |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card
        ≤ (4 : ℝ) ^ d.primeFactors.card * (2 : ℝ) ^ d.primeFactors.card :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (8 : ℝ) ^ d.primeFactors.card := by
          rw [← mul_pow]
          norm_num
  calc
    (sgBoundingSieve x z).errSum (BoundingSieve.lambdaSquared w) ≤
        ∑ d ∈ (primorial z).divisors,
          |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := hstart
    _ = ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
          |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := hfiltereq
    _ ≤ ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
          (8 : ℝ) ^ d.primeFactors.card := hpoint

theorem two_pow_primeFactors_card_le_self (d : ℕ) (hd : d ≠ 0) :
    2 ^ d.primeFactors.card ≤ d := by
  have hleprod : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors hp).two_le
  have hprodle : (∏ p ∈ d.primeFactors, p) ≤ d := by
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
  exact hleprod.trans hprodle

theorem eight_pow_primeFactors_card_le_cube (d : ℕ) (hd : d ≠ 0) :
    8 ^ d.primeFactors.card ≤ d ^ 3 := by
  have h2 := two_pow_primeFactors_card_le_self d hd
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 d.primeFactors.card,
    pow_mul]
  exact Nat.pow_le_pow_left h2 3

theorem sum_eight_pow_primeFactors_card_le_cutoff_pow_eight (z R : ℕ) (hR : 1 ≤ R) :
    (∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (8 : ℝ) ^ d.primeFactors.card) ≤ (R : ℝ) ^ 8 := by
  let F : Finset ℕ := (primorial z).divisors.filter (fun d => d ≤ R ^ 2)
  have hterm : (∑ d ∈ F, (8 : ℝ) ^ d.primeFactors.card) ≤
      ∑ d ∈ F, (d : ℝ) ^ 3 := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdP : d ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd0 : d ≠ 0 := by
      exact ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hdP
    exact_mod_cast eight_pow_primeFactors_card_le_cube d hd0
  have hbound : (∑ d ∈ F, (d : ℝ) ^ 3) ≤ ∑ _d ∈ F, ((R : ℝ) ^ 2) ^ 3 := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdle : d ≤ R ^ 2 := (Finset.mem_filter.mp hd).2
    have hdreal : (d : ℝ) ≤ R ^ 2 := by exact_mod_cast hdle
    exact pow_le_pow_left₀ (by positivity) hdreal 3
  have hcard : F.card ≤ R ^ 2 := by
    have hsub : F ⊆ Finset.Icc 1 (R ^ 2) := by
      intro d hd
      have hdP : d ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hdP)
      exact Finset.mem_Icc.mpr ⟨hdpos, (Finset.mem_filter.mp hd).2⟩
    calc
      F.card ≤ (Finset.Icc 1 (R ^ 2)).card := Finset.card_le_card hsub
      _ = R ^ 2 := by simp
  calc
    (∑ d ∈ F, (8 : ℝ) ^ d.primeFactors.card) ≤ ∑ d ∈ F, (d : ℝ) ^ 3 := hterm
    _ ≤ ∑ _d ∈ F, ((R : ℝ) ^ 2) ^ 3 := hbound
    _ = (F.card : ℝ) * ((R : ℝ) ^ 2) ^ 3 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) ^ 2 * ((R : ℝ) ^ 2) ^ 3 := by
      have hcardR : (F.card : ℝ) ≤ (R ^ 2 : ℝ) := by exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (R : ℝ) ^ 8 := by
      ring

/-- A deliberately crude but simple polynomial error bound.  It is far from
optimal, but any fixed exponent suffices for the subsequent choice of a small
power of `x` as the Selberg cutoff. -/
theorem piSG_le_truncated_optimal_crude_error (x z R : ℕ) (hR : 1 ≤ R) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) R +
      (R : ℝ) ^ 8 := by
  have hparam := piSG_le_truncated_optimal_parametric x z R hR
  have herr := sgBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum x z R hR
  have hsum := sum_eight_pow_primeFactors_card_le_cutoff_pow_eight z R hR
  linarith

end PsiQ2
