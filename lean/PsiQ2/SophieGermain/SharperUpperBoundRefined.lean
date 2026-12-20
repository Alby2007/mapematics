import PsiQ2.SophieGermain.Hyperbola
import PsiQ2.SophieGermain.SharpenedErrorRefined
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The truncated-optimal Sophie Germain sieve bound with the refined
divisor-remainder estimate `S6(y) <= y Q6(log y)` of
`SophieGermain/SharpenedErrorRefined.lean` in place of the crude
`y (log y + 1)^5`.  Parallel to `SophieGermain/SharperUpperBound.lean`;
nothing here replaces the original declarations.  Upper bounds only.
-/

noncomputable section

open Nat hiding log
open Finset Real

namespace PsiQ2

/-- The degree-five polynomial `Q₆(t) = t⁵/120 + 5t⁴/24 + 5t³/3 + 5t² + 5t + 1`
giving the refined divisor-sum remainder.  Packaging uses the named form so
that the error term stays a single atom in linear arithmetic. -/
noncomputable def sgRemPoly6 (t : ℝ) : ℝ := (((1 : ℝ)/120) * t^5 + ((5 : ℝ)/24) * t^4 + ((5 : ℝ)/3) * t^3 + (5 : ℝ) * t^2 + (5 : ℝ) * t^1 + (1 : ℝ) * t^0)

/-- Unfolding `sgRemPoly6`. -/
theorem sgRemPoly6_apply (t : ℝ) :
    sgRemPoly6 t = (((1 : ℝ)/120) * t^5 + ((5 : ℝ)/24) * t^4 + ((5 : ℝ)/3) * t^3 + (5 : ℝ) * t^2 + (5 : ℝ) * t^1 + (1 : ℝ) * t^0) := rfl

/-- The refined error polynomial is non-negative on non-negative arguments. -/
theorem sgRemPoly6_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sgRemPoly6 t := by
  unfold sgRemPoly6
  positivity

/-- The refined error polynomial is monotone on non-negative arguments. -/
theorem sgRemPoly6_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    sgRemPoly6 u ≤ sgRemPoly6 v := by
  have p5 : u ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ hu huv 5
  have p4 : u ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hu huv 4
  have p3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu huv 3
  have p2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu huv 2
  have p1 : u ^ 1 ≤ v ^ 1 := pow_le_pow_left₀ hu huv 1
  have c5 : (1 : ℝ) / 120 * u ^ 5 ≤ 1 / 120 * v ^ 5 :=
    mul_le_mul_of_nonneg_left p5 (by norm_num)
  have c4 : (5 : ℝ) / 24 * u ^ 4 ≤ 5 / 24 * v ^ 4 :=
    mul_le_mul_of_nonneg_left p4 (by norm_num)
  have c3 : (5 : ℝ) / 3 * u ^ 3 ≤ 5 / 3 * v ^ 3 :=
    mul_le_mul_of_nonneg_left p3 (by norm_num)
  have c2 : (5 : ℝ) * u ^ 2 ≤ 5 * v ^ 2 :=
    mul_le_mul_of_nonneg_left p2 (by norm_num)
  have c1 : (5 : ℝ) * u ^ 1 ≤ 5 * v ^ 1 :=
    mul_le_mul_of_nonneg_left p1 (by norm_num)
  unfold sgRemPoly6
  linarith

/-- The truncated primorial divisor sum with the refined polylogarithmic
bound.  Parallel to `primorial_truncated_six_pow_sum_le`. -/
theorem primorial_truncated_six_pow_sum_le_refined (z R : ℕ) (hR : 1 ≤ R) :
    (∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (6 : ℝ) ^ d.primeFactors.card) ≤
      ((R ^ 2 : ℕ) : ℝ) * sgRemPoly6 (Real.log ((R ^ 2 : ℕ) : ℝ)) := by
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
  rw [sgRemPoly6_apply]
  exact hextend.trans (sum_squarefree_six_pow_primeFactors_card_le_refined (R ^ 2) hy)

/-- The Sophie Germain truncated-optimal bound with the refined
polylogarithmic divisor error.  Parallel to
`piSG_le_truncated_optimal_sharpened_error`. -/
theorem piSG_le_truncated_optimal_refined_error (x z R : ℕ) (hR : 1 ≤ R) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) R +
      ((R ^ 2 : ℕ) : ℝ) * sgRemPoly6 (Real.log ((R ^ 2 : ℕ) : ℝ)) := by
  have hparam := piSG_le_truncated_optimal_parametric x z R hR
  have herrsix := sgBoundingSieve_errSum_truncatedOptimal_le_six_pow_sum x z R hR
  have herrsum := primorial_truncated_six_pow_sum_le_refined z R hR
  linarith

/-- The dyadic-cutoff Sophie Germain bound with the refined divisor error,
parallel to `piSG_le_of_denominator_bound`.  The error term is stated with
the polynomial evaluated at `2 log(2^k) = log(2^{2k})`. -/
theorem piSG_le_of_denominator_bound_refined
    (x z k : ℕ) {a : ℝ} (hk : 1 ≤ k) (hz : 2 ^ k ≤ z)
    (ha : 0 < a)
    (hD : a * (Real.log (2 ^ k : ℕ)) ^ 2 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (1 / a) * (x : ℝ) / (Real.log (2 ^ k : ℕ)) ^ 2 +
      ((((2 ^ k) ^ 2 : ℕ) : ℝ)) *
        sgRemPoly6 (2 * Real.log (((2 ^ k : ℕ) : ℝ))) := by
  have hR1 : 1 ≤ 2 ^ k := by
    have hRpos : 0 < 2 ^ k := by positivity
    omega
  have hbase := piSG_le_truncated_optimal_refined_error x z (2 ^ k) hR1
  have hlogpos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    apply Real.log_pos
    have htwo : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)
    norm_num at htwo ⊢
    linarith
  have hmain : (x : ℝ) /
        truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) ≤
      (1 / a) * (x : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
    have hxnonneg : 0 ≤ (x : ℝ) := by positivity
    have hquadpos : 0 < a * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by positivity
    have hmain0 := div_le_div_of_nonneg_left hxnonneg hquadpos hD
    have hrw : (x : ℝ) / (a * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2) =
        (1 / a) * (x : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
      ring
    exact hmain0.trans_eq hrw
  have hlogsq : Real.log ((((2 ^ k) ^ 2 : ℕ)) : ℝ) =
      2 * Real.log ((2 ^ k : ℕ) : ℝ) := by
    have hRposreal : 0 < ((2 ^ k : ℕ) : ℝ) := by positivity
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hlogsq] at hbase
  linarith

end PsiQ2
