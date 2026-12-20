import PsiQ2.SophieGermain.BrunTitchmarsh

/-!
# Explicit analytic packaging of the progression sieve

This file keeps the numerically explicit real-analytic estimates separate
from the combinatorial sieve construction in `BrunTitchmarsh.lean`.
-/

noncomputable section
namespace PsiQ2

/-- The finite Selberg bound with the sieve height and weight cutoff both
equal to `R`, using the crude polynomial error estimate. -/
theorem primeCountingAP_le_truncated_optimal_crude
    (x ℓ a R : ℕ) (hR : 1 ≤ R) (hℓ : ℓ.Prime) :
    (primeCountingAP x ℓ a : ℝ) ≤ (R + 1 : ℝ) +
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator
        (primesAPBoundingSieve x R ℓ a) R +
      (R : ℝ) ^ 6 := by
  have hparam := primeCountingAP_le_truncated_optimal_parametric x R ℓ a R hR
  have herr := primesAP_errSum_truncatedOptimal_le_sixth_pow x R ℓ a R hR hℓ
  linarith

/-- The integer quotient `x / ℓ` is within a factor of two of the real quotient
`x / ℓ` once the latter is at least two. -/
theorem natCast_div_ge_half_div (x ℓ : ℕ) (hℓ : 0 < ℓ)
    (hu : 2 ≤ (x : ℝ) / ℓ) :
    (x : ℝ) / ℓ / 2 ≤ ((x / ℓ : ℕ) : ℝ) := by
  let q : ℕ := x / ℓ
  have hmodlt : x % ℓ < ℓ := Nat.mod_lt x hℓ
  have hdm : ℓ * q + x % ℓ = x := by
    dsimp [q]
    exact Nat.div_add_mod x ℓ
  have hnlt : x < ℓ * (q + 1) := by
    calc
      x = ℓ * q + x % ℓ := hdm.symm
      _ < ℓ * q + ℓ := Nat.add_lt_add_left hmodlt _
      _ = ℓ * (q + 1) := by rw [mul_add, mul_one]
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hxlt : (x : ℝ) < (ℓ : ℝ) * ((q : ℝ) + 1) := by
    exact_mod_cast hnlt
  have hu_lt : (x : ℝ) / ℓ < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hℓR]
    rwa [mul_comm] at hxlt
  linarith

/-- If `log u` is bounded by a complementary fractional power, then the
remaining fractional power is bounded by `u/log u`.  This elementary lemma is
what controls the polynomial sieve error relative to the Brun--Titchmarsh main
scale. -/
theorem rpow_le_mul_div_log_of_log_le_complement
    {u r C : ℝ} (hu : 0 < u) (hlogu : 0 < Real.log u)
    (h : Real.log u ≤ C * u ^ (1 - r)) :
    u ^ r ≤ C * u / Real.log u := by
  have hprod : u ^ r * u ^ (1 - r) = u := by
    rw [← Real.rpow_add hu r (1 - r)]
    ring_nf
    exact Real.rpow_one u
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu.le r)
  have hright : u ^ r * (C * u ^ (1 - r)) = C * u := by
    calc
      u ^ r * (C * u ^ (1 - r)) = C * (u ^ r * u ^ (1 - r)) := by ring
      _ = C * u := by rw [hprod]
  have hmul' : u ^ r * Real.log u ≤ C * u := by
    rwa [hright] at hmul
  exact (le_div_iff₀ hlogu).mpr hmul'

theorem apSeventhDyadic_cast_le_rpow_seventh {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 0 ≤ u) (hqu : (q : ℝ) ≤ u) :
    (apSeventhDyadic q : ℝ) ≤ u ^ (1 / 7 : ℝ) := by
  have hR7nat := apSeventhDyadic_pow_seven_le q hq
  have hR7base : (((apSeventhDyadic q ^ 7 : ℕ) : ℝ)) ≤ (q : ℝ) := by
    exact_mod_cast hR7nat
  rw [Nat.cast_pow] at hR7base
  have hR7 : (apSeventhDyadic q : ℝ) ^ 7 ≤ u := hR7base.trans hqu
  have hRnonneg : 0 ≤ (apSeventhDyadic q : ℝ) := by positivity
  have hR7r : (apSeventhDyadic q : ℝ) ^ (((7 : ℕ) : ℝ)) ≤ u := by
    rw [Real.rpow_natCast]
    exact hR7
  have h := (Real.le_rpow_inv_iff_of_pos hRnonneg hu (by norm_num : 0 < (((7 : ℕ) : ℝ)))).mpr hR7r
  simpa [one_div] using h

theorem apSeventhDyadic_pow_six_le_rpow {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hqu : (q : ℝ) ≤ u) :
    (apSeventhDyadic q : ℝ) ^ 6 ≤ u ^ (6 / 7 : ℝ) := by
  have hle := apSeventhDyadic_cast_le_rpow_seventh hq hu.le hqu
  have hRnonneg : 0 ≤ (apSeventhDyadic q : ℝ) := by positivity
  have hpow := pow_le_pow_left₀ hRnonneg hle 6
  have hEq : (u ^ (1 / 7 : ℝ)) ^ 6 = u ^ (6 / 7 : ℝ) := by
    calc
      (u ^ (1 / 7 : ℝ)) ^ 6 = (u ^ (1 / 7 : ℝ)) ^ (((6 : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ 6).symm
      _ = u ^ ((1 / 7 : ℝ) * 6) := (Real.rpow_mul hu.le (1 / 7 : ℝ) (((6 : ℕ) : ℝ))).symm
      _ = u ^ (6 / 7 : ℝ) := by ring_nf
  calc
    (apSeventhDyadic q : ℝ) ^ 6 ≤ (u ^ (1 / 7 : ℝ)) ^ 6 := hpow
    _ = u ^ (6 / 7 : ℝ) := hEq

end PsiQ2
