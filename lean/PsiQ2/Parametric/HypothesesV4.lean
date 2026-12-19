import PsiQ2.Parametric.Hypotheses
import PsiQ2.General.NonNormalSylowGeneral
import PsiQ2.General.SylowIndexQ

/-!
# Numerical hypotheses for the v4 parametric residual bound

The v4 framework replaces the index-`4r` Step 1′ input by the weaker threshold
implied by `tau q < c`.  The exceptional non-normal Sylow branch is then
bounded uniformly by `tau q`.
-/

namespace PsiQ2

/-- The numerical input for the index-`qr` parametric assembly.  The `case3`
and `step4b` fields are the same arithmetic inputs as in the v2/v3 bundles. -/
structure Q2HypothesesV4 (q : ℕ) (c : ℚ) : Prop where
  q_prime : q.Prime
  q_ge_five : 5 ≤ q
  c_pos : 0 < c
  tau : tau q < c
  case3 : ∀ r : ℕ, r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) →
    hlmF (r : ℚ) ≤ c
  step4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c

/-- The widened Step 1 threshold is below `tau q`. -/
lemma step1_q_threshold_lt_tau {q : ℕ} (hq : 3 ≤ q) :
    ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) < tau q := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℚ) ≠ 0 := hqpos.ne'
  have hq2ne : ((q : ℚ) ^ 2 + 3 * q + 3) ≠ 0 := by positivity
  have hdiff : tau q - ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) =
      (2 * (q : ℚ) + 3) *
        ((q : ℚ) ^ 4 + 2 * (q : ℚ) ^ 3 + 7 * (q : ℚ) ^ 2 + 12 * q + 4) /
        (2 * (q : ℚ) ^ 4 * (q + 2) * ((q : ℚ) ^ 2 + 3 * q + 3)) := by
    unfold tau
    field_simp [hqne, hq2ne]
    ring
  have hpos : 0 < tau q - ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) := by
    rw [hdiff]
    positivity
  linarith

/-- The largest value of `(r+1)/(q²r)` for primes `r` above `q` occurs at the
first possible odd prime shift `r = q+2`. -/
lemma step1_q_ratio_le_threshold {q r : ℕ} (hq : 3 ≤ q) (hrge : q + 2 ≤ r) :
    ((r : ℚ) + 1) / ((q : ℚ) ^ 2 * r) ≤
      ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℚ) ≠ 0 := hqpos.ne'
  have hrpos : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrne : (r : ℚ) ≠ 0 := hrpos.ne'
  have hq2ne : ((q : ℚ) + 2) ≠ 0 := by positivity
  have hdiff : ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) -
      ((r : ℚ) + 1) / ((q : ℚ) ^ 2 * r) =
      ((r : ℚ) - q - 2) / ((q : ℚ) ^ 2 * r * (q + 2)) := by
    field_simp [hqne, hrne, hq2ne]
    ring
  have hnonneg : 0 ≤ ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) -
      ((r : ℚ) + 1) / ((q : ℚ) ^ 2 * r) := by
    rw [hdiff]
    have hrgeQ : ((q : ℚ) + 2) ≤ r := by exact_mod_cast hrge
    have hnum : 0 ≤ (r : ℚ) - q - 2 := by linarith
    exact div_nonneg hnum (by positivity)
  linarith

/-- The single numerical input `tau q < c` implies the coefficient inequality
needed for a cyclic subgroup of index below `qr`. -/
theorem step1Weak_of_tau {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hqge5 : 5 ≤ q) (htau : tau q < c) :
    ∀ r : ℕ, r.Prime → q < r →
      ((r : ℚ) + 1) < q * q * (r : ℚ) * c := by
  intro r hrprime hqr
  have hrge : q + 2 ≤ r :=
    add_two_le_of_odd_primes_lt hqprime hqge5 hrprime hqr
  have hratiole := step1_q_ratio_le_threshold (q := q) (r := r) (by omega) hrge
  have hthresholdlt : ((q : ℚ) + 3) / ((q : ℚ) ^ 2 * (q + 2)) < c :=
    (step1_q_threshold_lt_tau (q := q) (by omega)).trans htau
  have hratiolt : ((r : ℚ) + 1) / ((q : ℚ) ^ 2 * r) < c :=
    lt_of_le_of_lt hratiole hthresholdlt
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqprime.pos
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hrprime.pos
  have hdenpos : (0 : ℚ) < (q : ℚ) ^ 2 * r := by positivity
  have hmul := mul_lt_mul_of_pos_right hratiolt hdenpos
  have hdenne : ((q : ℚ) ^ 2 * r) ≠ 0 := hdenpos.ne'
  have hleft : ((r : ℚ) + 1) / ((q : ℚ) ^ 2 * r) * ((q : ℚ) ^ 2 * r) =
      (r : ℚ) + 1 := div_mul_cancel₀ _ hdenne
  rw [hleft] at hmul
  have htarget : (r : ℚ) + 1 < c * ((q : ℚ) ^ 2 * r) := hmul
  calc
    ((r : ℚ) + 1) < c * ((q : ℚ) ^ 2 * r) := htarget
    _ = q * q * (r : ℚ) * c := by ring

end PsiQ2
