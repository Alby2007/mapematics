import PsiQ2.SophieGermain.LowerBound.BrunMainTerm
import PsiQ2.SophieGermain.LowerBound.BrunMertensRefined

/-!
# The Euler product lower bound at exponent exactly 2

Substituting the explicit prime-reciprocal bound with leading constant `1`
(`sum_primesLE_reciprocal_le_log_log_add`, Brief 47 WS2) into the per-prime
comparison of `BrunMainTerm` — which is input-independent and reused verbatim —
recovers the classical dimension-2 exponent: `V(z) ≥ c/(log z)²` with explicit
crude `c`. Brief 45's exponent-16 statements are untouched; these are additional
theorems. All constants crude and explicit, per the brief: no optimization.
-/

noncomputable section

open Nat Finset

namespace PsiQ2

/-- The constant in the exponent-2 product bound: twice the WS2 Mertens constant
plus the quadratic-tail and exceptional-prime contributions. -/
noncomputable def sgExpTwoConst : ℝ :=
  2 * (1 + Real.log 4 * (Real.log 2)⁻¹ +
    Real.log 2 * ((Real.log 2)⁻¹ - (Real.log 3)⁻¹) - Real.log (Real.log 2)) + 16 + Real.log 3

/-- **The exponent-2 product logarithm bound**: the same derivation as
`neg_log_sgEulerProduct_le` with the improved reciprocal input. -/
theorem neg_log_sgEulerProduct_le_exp_two {z : ℕ} (hz : 4 ≤ z) :
    -Real.log (sgEulerProduct z) ≤
      2 * Real.log (Real.log z) + sgExpTwoConst := by
  have hfac : ∀ p ∈ Nat.primesLE z, (1 - sgNu p) ≠ 0 := by
    intro p hp
    exact (one_sub_sgNu_pos_of_prime (Nat.mem_primesLE.mp hp).2).ne'
  have hlogprod : Real.log (sgEulerProduct z) =
      ∑ p ∈ Nat.primesLE z, Real.log (1 - sgNu p) := Real.log_prod hfac
  have hneg : -Real.log (sgEulerProduct z) =
      ∑ p ∈ Nat.primesLE z, -Real.log (1 - sgNu p) := by
    rw [hlogprod, ← Finset.sum_neg_distrib]
  have hterm : ∑ p ∈ Nat.primesLE z, -Real.log (1 - sgNu p) ≤
      ∑ p ∈ Nat.primesLE z,
        (2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun p hp => neg_log_one_sub_sgNu_le (Nat.mem_primesLE.mp hp).2
  have hsplit : ∑ p ∈ Nat.primesLE z,
        (2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0)) =
      2 * (∑ p ∈ Nat.primesLE z, (1 : ℝ) / p) +
        8 * (∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2) +
        Real.log 3 * (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ p ∈ Nat.primesLE z, (2 : ℝ) / p = 2 * ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e2 : ∑ p ∈ Nat.primesLE z, 8 / (p : ℝ) ^ 2 =
        8 * ∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e3 : ∑ p ∈ Nat.primesLE z, Real.log 3 * (if p = 3 then (1 : ℝ) else 0) =
        Real.log 3 * ∑ p ∈ Nat.primesLE z, (if p = 3 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    rw [e1, e2, e3]
  have hrecip := sum_primesLE_reciprocal_le_log_log_add z hz
  have hsq := sum_primesLE_inv_sq_le_two z
  have hif : (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq' (Nat.primesLE z) 3 (fun _ => (1 : ℝ))]
    split_ifs <;> norm_num
  have hlog3nn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [hneg]
  calc ∑ p ∈ Nat.primesLE z, -Real.log (1 - sgNu p)
      ≤ ∑ p ∈ Nat.primesLE z,
          (2 / p + 8 / (p : ℝ) ^ 2 + Real.log 3 * (if p = 3 then (1 : ℝ) else 0)) := hterm
    _ = 2 * (∑ p ∈ Nat.primesLE z, (1 : ℝ) / p) +
          8 * (∑ p ∈ Nat.primesLE z, (1 / (p : ℝ)) ^ 2) +
          Real.log 3 * (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) := hsplit
    _ ≤ 2 * (Real.log (Real.log z) +
            (1 + Real.log 4 * (Real.log 2)⁻¹ +
              Real.log 2 * ((Real.log 2)⁻¹ - (Real.log 3)⁻¹) - Real.log (Real.log 2))) +
          8 * 2 + Real.log 3 * 1 := by
        have hm : Real.log 3 * (∑ p ∈ Nat.primesLE z, if p = 3 then (1 : ℝ) else 0) ≤
            Real.log 3 * 1 :=
          mul_le_mul_of_nonneg_left hif hlog3nn
        linarith
    _ = 2 * Real.log (Real.log z) + sgExpTwoConst := by unfold sgExpTwoConst; ring

/-- **The Euler product lower bound at exponent exactly 2**, exponential form. -/
theorem sgEulerProduct_ge_exp_neg_two {z : ℕ} (hz : 4 ≤ z) :
    Real.exp (-(2 * Real.log (Real.log z) + sgExpTwoConst)) ≤ sgEulerProduct z := by
  have hV := sgEulerProduct_pos z
  have hle := neg_log_sgEulerProduct_le_exp_two hz
  conv_rhs => rw [← Real.exp_log hV]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Positivity of the crude constant factor. -/
theorem exp_neg_sgExpTwoConst_pos : 0 < Real.exp (-sgExpTwoConst) := Real.exp_pos _

/-- **Power form**: `V(z) ≥ exp(−C')·(log z)⁻²` — the classical dimension-2 rate. -/
theorem sgEulerProduct_ge_const_mul_inv_log_sq {z : ℕ} (hz : 4 ≤ z) :
    Real.exp (-sgExpTwoConst) * (Real.log z)⁻¹ ^ 2 ≤ sgEulerProduct z := by
  have hle := sgEulerProduct_ge_exp_neg_two hz
  have hlogpos : (0 : ℝ) < Real.log z := by
    apply Real.log_pos
    exact_mod_cast (show 1 < z by omega)
  have hexpand : Real.exp (-(2 * Real.log (Real.log z) + sgExpTwoConst)) =
      Real.exp (-sgExpTwoConst) * (Real.log z)⁻¹ ^ 2 := by
    have h1 : Real.exp (-(2 * Real.log (Real.log z) + sgExpTwoConst)) =
        Real.exp (-2 * Real.log (Real.log z)) * Real.exp (-sgExpTwoConst) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : Real.exp (-2 * Real.log (Real.log z)) = ((Real.log z) ^ 2)⁻¹ := by
      have hexp2 : Real.exp (2 * Real.log (Real.log z)) = (Real.log z) ^ 2 := by
        have h : Real.exp (2 * Real.log (Real.log z)) =
            Real.exp (Real.log (Real.log z)) * Real.exp (Real.log (Real.log z)) := by
          rw [← Real.exp_add]
          ring_nf
        rw [h, Real.exp_log hlogpos, ← pow_two]
      have hneg : (-2 : ℝ) * Real.log (Real.log z) = -(2 * Real.log (Real.log z)) := by ring
      rw [hneg, Real.exp_neg, hexp2]
    rw [h1, h2, inv_pow, mul_comm]
  rw [hexpand] at hle
  exact hle

end PsiQ2
