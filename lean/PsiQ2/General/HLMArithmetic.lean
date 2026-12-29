import PsiQ2.General.CyclicArithmetic
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic certificates for the HLM second-maximal bound

The purely arithmetic polynomial comparisons consumed by the proof of
Herzog–Longobardi–Maj [4] (arXiv:1901.09662), Proposition 6, scoped to odd
`q`.  Every certificate here is a guided rational-arithmetic verification of
an inequality displayed with its cancellations in the extraction document
(`docs/gt_dependencies.md` §2.4): the Step-3 prime-power comparison, the
Step-4 index comparison, the Step-9 and Step-10 monotonicity inputs, and the
Step-11 final comparison.  No group theory appears in this module.
-/

namespace PsiQ2

/-- `f` in the factorized form the HLM proof uses: the numerator of `hlmF`
factors as `(x³−x+1)(x+1)`. -/
lemma hlmF_factor (x : ℚ) :
    hlmF x = (x ^ 3 - x + 1) * (x + 1) / (x ^ 5 + 1) := by
  dsimp [hlmF]
  ring_nf

/-- The positive coefficient `(q−1)(q³+1)` in the Step-4 comparison. -/
lemma hlm_coeff_pos {q : ℚ} (hq : 1 < q) : 0 < q ^ 4 - q ^ 3 + q - 1 := by
  have hfactor : q ^ 4 - q ^ 3 + q - 1 = (q - 1) * (q ^ 3 + 1) := by ring
  rw [hfactor]
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < q ^ 3 + 1 := by positivity
  exact mul_pos h1 h2

/-- Step-4 certificate, polynomial half: for `3 ≤ q`,
`q⁵ + 1 < (q⁴−q³+q−1)(q+2)`.  The displayed chain of [4] p. 6:
`(q⁴−q³+q−1)(q+2) > (q⁴−q³)(q+2) = q⁵+q⁴−2q³ > q⁵+1`. -/
lemma hlm_step4_poly {q : ℚ} (hq : 3 ≤ q) :
    q ^ 5 + 1 < (q ^ 4 - q ^ 3 + q - 1) * (q + 2) := by
  have hq1 : 1 < q := by linarith
  have hstep1 : (q ^ 4 - q ^ 3) * (q + 2) < (q ^ 4 - q ^ 3 + q - 1) * (q + 2) := by
    have hq2pos : 0 < q + 2 := by positivity
    apply mul_lt_mul_of_pos_right _ hq2pos
    have : 0 < q - 1 := by linarith
    linarith
  have hexpand : (q ^ 4 - q ^ 3) * (q + 2) = q ^ 5 + q ^ 4 - 2 * q ^ 3 := by ring
  have hfactor : q ^ 4 - 2 * q ^ 3 = q ^ 3 * (q - 2) := by ring
  have hq3ge : (27 : ℚ) ≤ q ^ 3 := by
    calc (27 : ℚ) = 3 ^ 3 := by norm_num
      _ ≤ q ^ 3 := by gcongr
  have hq2m : (1 : ℚ) ≤ q - 2 := by linarith
  have hprod : (27 : ℚ) ≤ q ^ 3 * (q - 2) := by
    calc (27 : ℚ) = 27 * 1 := by ring
      _ ≤ q ^ 3 * (q - 2) := mul_le_mul hq3ge hq2m (by norm_num) (by positivity)
  have hstep2 : q ^ 5 + 1 < q ^ 5 + q ^ 4 - 2 * q ^ 3 := by
    have : (1 : ℚ) < q ^ 4 - 2 * q ^ 3 := by
      rw [hfactor]
      linarith
    linarith
  calc
    q ^ 5 + 1 < q ^ 5 + q ^ 4 - 2 * q ^ 3 := hstep2
    _ = (q ^ 4 - q ^ 3) * (q + 2) := hexpand.symm
    _ < (q ^ 4 - q ^ 3 + q - 1) * (q + 2) := hstep1

/-- Step-4 certificate, assembled form: for `p ≥ q + 2` the averaged index
bound is below `p`, since `(p+1)(q⁵+1) < p·q·(q+1)·(q³−q+1)` — the difference
of the two sides is `p(q⁴−q³+q−1) − (q⁵+1)`, positive by the polynomial half. -/
lemma hlm_step4_comparison {p q : ℚ} (hq : 3 ≤ q) (hp : q + 2 ≤ p) :
    (p + 1) * (q ^ 5 + 1) < p * q * (q + 1) * (q ^ 3 - q + 1) := by
  have hq1 : 1 < q := by linarith
  have hcoeffpos := hlm_coeff_pos hq1
  have hkey := hlm_step4_poly hq
  have hscale : (q ^ 4 - q ^ 3 + q - 1) * (q + 2) ≤ (q ^ 4 - q ^ 3 + q - 1) * p :=
    mul_le_mul_of_nonneg_left hp hcoeffpos.le
  have hchain : q ^ 5 + 1 < (q ^ 4 - q ^ 3 + q - 1) * p := lt_of_lt_of_le hkey hscale
  have hdiff : p * q * (q + 1) * (q ^ 3 - q + 1) - (p + 1) * (q ^ 5 + 1) =
      p * (q ^ 4 - q ^ 3 + q - 1) - (q ^ 5 + 1) := by ring
  have hpos : 0 < p * (q ^ 4 - q ^ 3 + q - 1) - (q ^ 5 + 1) := by
    rw [mul_comm p]
    linarith
  linarith

/-- Step-3 index bound: for `3 ≤ q`, `(q⁵+1) ≤ q³(q³−q+1)`, so the averaged
index bound `(q⁵+1)/(q(q³−q+1))` in the prime-power case is at most `q²`. -/
lemma hlm_step3_index_bound {q : ℚ} (hq : 3 ≤ q) :
    q ^ 5 + 1 ≤ q ^ 3 * (q ^ 3 - q + 1) := by
  have hfac : q ^ 3 * (q ^ 3 - q + 1) - (q ^ 5 + 1) =
      q ^ 3 * (q ^ 3 - q ^ 2 - q + 1) - 1 := by ring
  have hpoly : q ^ 3 - q ^ 2 - q + 1 = (q - 1) ^ 2 * (q + 1) := by ring
  have hq3ge : (27 : ℚ) ≤ q ^ 3 := by
    calc (27 : ℚ) = 3 ^ 3 := by norm_num
      _ ≤ q ^ 3 := by gcongr
  have hp16 : (16 : ℚ) ≤ q ^ 3 - q ^ 2 - q + 1 := by
    rw [hpoly]
    have h1 : (4 : ℚ) ≤ (q - 1) ^ 2 := by
      calc (4 : ℚ) = (3 - 1) ^ 2 := by norm_num
        _ ≤ (q - 1) ^ 2 := by
          apply pow_le_pow_left₀ (by linarith)
          linarith
    have h2 : (4 : ℚ) ≤ q + 1 := by linarith
    calc (16 : ℚ) = 4 * 4 := by norm_num
      _ ≤ (q - 1) ^ 2 * (q + 1) := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hprod : (27 : ℚ) * 16 ≤ q ^ 3 * (q ^ 3 - q ^ 2 - q + 1) :=
    mul_le_mul hq3ge hp16 (by norm_num) (by positivity)
  nlinarith

/-- Step-3 certificate: the prime-power final comparison of [4] p. 5.  The
difference of the two sides is exactly `(n²−q⁴)(q−1)²/(q²(q⁵+1))`, which is
non-negative for `q⁴ ≤ n²`. -/
lemma hlm_step3_comparison {q n : ℚ} (hq : 3 ≤ q) (hn : q ^ 4 ≤ n ^ 2) :
    (q ^ 2 + q - 1) / (q ^ 2 * (q + 1)) * n ^ 2 + 1 / (q + 1) ≤
      ((q ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1)) * (q * n ^ 2 + 1) / (q + 1) := by
  have hqpos : 0 < q := by linarith
  have hd2 : 0 < q + 1 := by positivity
  have hd3 : 0 < q ^ 5 + 1 := by positivity
  have hn2 : 0 ≤ n ^ 2 - q ^ 4 := sub_nonneg.mpr hn
  have hq1sq : 0 ≤ (q - 1) ^ 2 := sq_nonneg _
  have hnum : 0 ≤ (n ^ 2 - q ^ 4) * (q - 1) ^ 2 := mul_nonneg hn2 hq1sq
  have hdenom : 0 < q ^ 2 * (q ^ 5 + 1) := by positivity
  have hdiffnonneg : 0 ≤ (n ^ 2 - q ^ 4) * (q - 1) ^ 2 / (q ^ 2 * (q ^ 5 + 1)) :=
    div_nonneg hnum hdenom.le
  have key : ((q ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1)) * (q * n ^ 2 + 1) / (q + 1) -
      ((q ^ 2 + q - 1) / (q ^ 2 * (q + 1)) * n ^ 2 + 1 / (q + 1)) =
      (n ^ 2 - q ^ 4) * (q - 1) ^ 2 / (q ^ 2 * (q ^ 5 + 1)) := by
    have hne1 : q ≠ 0 := ne_of_gt hqpos
    have hne2 : q + 1 ≠ 0 := ne_of_gt hd2
    have hne3 : q ^ 5 + 1 ≠ 0 := ne_of_gt hd3
    field_simp
    ring
  have hgoal : 0 ≤ ((q ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1)) * (q * n ^ 2 + 1) / (q + 1) -
      ((q ^ 2 + q - 1) / (q ^ 2 * (q + 1)) * n ^ 2 + 1 / (q + 1)) := by
    rw [key]
    exact hdiffnonneg
  linarith

/-- Step-10 monotonicity input: `x ↦ 1/(x²−x+1)` is antitone; consumed at
`3 ≤ q ≤ r` in the form `1/(r²−r+1) ≤ 1/(q²−q+1)`. -/
lemma hlm_inv_quad_antitone {q r : ℚ} (hq : 3 ≤ q) (hqr : q ≤ r) :
    1 / (r ^ 2 - r + 1) ≤ 1 / (q ^ 2 - q + 1) := by
  have hqpos : 0 < q ^ 2 - q + 1 := by nlinarith [hq]
  have hrpos : 0 < r ^ 2 - r + 1 := by nlinarith [hq, hqr]
  apply one_div_le_one_div_of_le hqpos
  have hdiff : (r ^ 2 - r + 1) - (q ^ 2 - q + 1) = (r - q) * (r + q - 1) := by ring
  have hrq1 : 0 ≤ r + q - 1 := by linarith
  nlinarith

/-- Step-9 monotonicity input: `x ↦ (x+1)/x²` is antitone on positives.  The
cross-multiplied difference factors as `(y−x)(xy+x+y)/(x²y²)`. -/
lemma hlm_succ_div_sq_antitone {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) :
    (y + 1) / y ^ 2 ≤ (x + 1) / x ^ 2 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  rw [div_le_div_iff₀ hy2 hx2]
  have hfactor : (x + 1) * y ^ 2 - (y + 1) * x ^ 2 = (y - x) * (x * y + x + y) := by ring
  have hpos : 0 ≤ (y - x) * (x * y + x + y) := by
    apply mul_nonneg (sub_nonneg.mpr hxy)
    have hxy_pos : 0 < x * y := mul_pos hx hy
    linarith
  nlinarith

/-- Step-9 assembled form: for `q + 2 ≤ p`, `(p+1)/p² ≤ (q+3)/(q+2)²`. -/
lemma hlm_step9_comparison {p q : ℚ} (hq : 3 ≤ q) (hp : q + 2 ≤ p) :
    (p + 1) / p ^ 2 ≤ (q + 3) / (q + 2) ^ 2 := by
  have hq2pos : 0 < q + 2 := by positivity
  have hanti : (p + 1) / p ^ 2 ≤ ((q + 2) + 1) / (q + 2) ^ 2 :=
    hlm_succ_div_sq_antitone hq2pos hp
  have heq : ((q + 2) + 1) / (q + 2) ^ 2 = (q + 3) / (q + 2) ^ 2 := by ring_nf
  rw [heq] at hanti
  exact hanti

/-- Step-11 piece A: `(q+3)/(q+2)² < 1/(q+1)` for positive `q`, the denominator
slackening `q²+4q+4 > q²+4q+3 = (q+1)(q+3)` of [4] p. 7. -/
lemma hlm_step11_pieceA {q : ℚ} (hq : 0 < q) :
    (q + 3) / (q + 2) ^ 2 < 1 / (q + 1) := by
  have hd1 : 0 < (q + 2) ^ 2 := by positivity
  have hd2 : 0 < q + 1 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- Step-11 piece C, polynomial half: `3q⁵+q²+2 < q⁶+q³` for `3 ≤ q`; the
difference is `q⁵(q−3) + (q³−q²−2)` with both summands non-negative and the
second strictly positive. -/
lemma hlm_step11_poly {q : ℚ} (hq : 3 ≤ q) :
    3 * q ^ 5 + q ^ 2 + 2 < q ^ 6 + q ^ 3 := by
  have h1 : 0 ≤ q ^ 5 * (q - 3) := by
    apply mul_nonneg (by positivity)
    linarith
  have h2 : 0 < q ^ 3 - q ^ 2 - 2 := by
    have hq2ge : (9 : ℚ) ≤ q ^ 2 := by
      calc (9 : ℚ) = 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := by gcongr
    have hq1 : 2 ≤ q - 1 := by linarith
    have hprod : (18 : ℚ) ≤ q ^ 2 * (q - 1) := by
      calc (18 : ℚ) = 9 * 2 := by ring
        _ ≤ q ^ 2 * (q - 1) := mul_le_mul hq2ge hq1 (by norm_num) (by positivity)
    have hfac : q ^ 3 - q ^ 2 - 2 = q ^ 2 * (q - 1) - 2 := by ring
    rw [hfac]
    linarith
  have key : q ^ 6 + q ^ 3 - (3 * q ^ 5 + q ^ 2 + 2) =
      q ^ 5 * (q - 3) + (q ^ 3 - q ^ 2 - 2) := by ring
  nlinarith

/-- Step-11 final comparison certificate of [4] p. 7: for `3 ≤ q`,
`1/(q²−q+1) + (q+3)/(q+2)² < f(q)`.  The paper notes this fails at `q = 2`
(`341 < 336` fails) and is barely true at `q = 3` (`4087 < 4375`). -/
lemma hlm_step11_comparison {q : ℚ} (hq : 3 ≤ q) :
    1 / (q ^ 2 - q + 1) + (q + 3) / (q + 2) ^ 2 < hlmF q := by
  have hqpos : 0 < q := by linarith
  have hd1 : 0 < q ^ 2 - q + 1 := by nlinarith [hq]
  have hd2 : 0 < q + 1 := by positivity
  have hd3 : 0 < q ^ 3 + 1 := by positivity
  have hd5 : 0 < q ^ 5 + 1 := by positivity
  have pieceB : 1 / (q ^ 2 - q + 1) + 1 / (q + 1) = (q ^ 2 + 2) / (q ^ 3 + 1) := by
    have hne1 : q ^ 2 - q + 1 ≠ 0 := ne_of_gt hd1
    have hne2 : q + 1 ≠ 0 := ne_of_gt hd2
    rw [div_add_div _ _ hne1 hne2]
    have hfactor : (q ^ 2 - q + 1) * (q + 1) = q ^ 3 + 1 := by ring
    rw [hfactor]
    congr 1
    ring
  have hstrict : 1 / (q ^ 2 - q + 1) + (q + 3) / (q + 2) ^ 2 <
      (q ^ 2 + 2) / (q ^ 3 + 1) := by
    rw [← pieceB]
    have := hlm_step11_pieceA hqpos
    linarith
  have hpoly := hlm_step11_poly hq
  have hlmq : hlmF q = (q ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1) := hlmF_factor q
  have hfinal : (q ^ 2 + 2) / (q ^ 3 + 1) <
      (q ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1) := by
    rw [div_lt_div_iff₀ hd3 hd5]
    have hdiff : (q ^ 3 - q + 1) * (q + 1) * (q ^ 3 + 1) - (q ^ 2 + 2) * (q ^ 5 + 1) =
        (q ^ 6 + q ^ 3 - (3 * q ^ 5 + q ^ 2 + 2)) + (q ^ 3 - q + 1) * (q + 1) := by ring
    have hp2 : 0 < (q ^ 3 - q + 1) * (q + 1) := by
      have hq3q : 0 < q ^ 3 - q + 1 := by nlinarith [hq]
      exact mul_pos hq3q hd2
    have hbig : 0 < q ^ 6 + q ^ 3 - (3 * q ^ 5 + q ^ 2 + 2) := by linarith
    nlinarith
  rw [hlmq]
  exact lt_trans hstrict hfinal

end PsiQ2
