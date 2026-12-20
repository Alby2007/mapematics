# Assembles RefinedInterval40.lean: fixed-dyadic-interval packaging with the
# refined (polynomial) divisor error.
poly = open('/tmp/poly.txt', encoding='utf-8').read()
packaging = open('/tmp/packaging40.txt', encoding='utf-8').read()

polyk = poly.replace('(Real.log y)', '(2 * Real.log ((2 ^ k : ℕ) : ℝ))')
polyu = poly.replace('(Real.log y)', 'u')
polyv = poly.replace('(Real.log y)', 'v')
poly2khi = poly.replace('(Real.log y)', '(2 * ((k : ℝ) * hi))')

defn = '''/-- The fixed-dyadic-interval constant with the refined denominator and the
refined (polynomial) divisor error, parallel to
`fixedDyadicIntervalConstantRefined`. -/
noncomputable def fixedDyadicIntervalConstant40 (k a b : ℕ) : ℝ :=
  ((b : ℝ) * Real.log 2) ^ 2 /
      (((k : ℝ) * Real.log 2) ^ 2 / 3 + strip2f1 * ((k : ℝ) * Real.log 2) +
        strip2f0 - 4 * (1 / 2 : ℝ) ^ k) +
    (((((2 ^ k) ^ 2 : ℕ) : ℝ) *
          (POLYK) +
        ((2 ^ k : ℕ) : ℝ) + 1) *
      ((b : ℝ) * Real.log 2) ^ 2) /
      ((2 ^ a : ℕ) : ℝ)

'''
defn = defn.replace('POLYK', polyk)

# monotonicity of the polynomial, in the form needed by the surrogate
monohelp = '''/-- The refined error polynomial is monotone on non-negative arguments. -/
theorem refinedErrorPoly_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (POLYU) ≤ (POLYV) := by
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
  linarith

'''
monohelp = monohelp.replace('POLYU', polyu).replace('POLYV', polyv)

upperdef = '''/-- A rational-interval upper surrogate for the refined-polynomial fixed
interval constant, parallel to `fixedDyadicIntervalConstantRefinedUpper`. -/
noncomputable def fixedDyadicIntervalConstant40Upper
    (k a b : ℕ) (lo hi : ℝ) : ℝ :=
  ((b : ℝ) * hi) ^ 2 /
      (((k : ℝ) * lo) ^ 2 / 3 + (-0.2160) * ((k : ℝ) * hi) + 2.8400 -
        4 * (1 / 2 : ℝ) ^ k) +
    (((((2 ^ k) ^ 2 : ℕ) : ℝ) *
          (POLY2KHI) +
        ((2 ^ k : ℕ) : ℝ) + 1) *
      ((b : ℝ) * hi) ^ 2) /
      ((2 ^ a : ℕ) : ℝ)

'''
upperdef = upperdef.replace('POLY2KHI', poly2khi)

# the surrogate bound: adapt fixedConstantRefined_le_upper.
# read the original and transform.
src = open('lean/PsiQ2/SophieGermain/RefinedInterval.lean', encoding='utf-8').read()
start = src.index('/-- The surrogate bounds the true refined constant from above. -/')
end = src.index('/-- A fixed-`k` dyadic interval bound with the refined constant checked')
upperproof = src[start:end]
upperproof = upperproof.replace('fixedConstantRefined_le_upper', 'fixedConstant40_le_upper')
upperproof = upperproof.replace('fixedDyadicIntervalConstantRefinedUpper', 'fixedDyadicIntervalConstant40Upper')
upperproof = upperproof.replace('fixedDyadicIntervalConstantRefined k a b', 'fixedDyadicIntervalConstant40 k a b')
# replace the monotonicity block
oldblock = '''  have hfacestep : 2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) * hi) + 1 := by
    rw [hnumlo]
    linarith [hkhi_step]
  have hfacenonneg : 0 \u2264 2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1 := by positivity
  have hface5 : (2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5 \u2264
      (2 * ((k : ℝ) * hi) + 1) ^ 5 :=
    pow_le_pow_left\u2080 hfacenonneg hfacestep 5'''
newblock = '''  have hfacestep : 2 * Real.log ((2 ^ k : ℕ) : ℝ) \u2264 2 * ((k : ℝ) * hi) := by
    rw [hnumlo]
    linarith [hkhi_step]
  have hfacenonneg : 0 \u2264 2 * Real.log ((2 ^ k : ℕ) : ℝ) := by positivity
  have hface5 := refinedErrorPoly_mono hfacenonneg hfacestep'''
assert oldblock in upperproof, 'mono block not found'
upperproof = upperproof.replace(oldblock, newblock)
# replace error atoms inside upperproof
polyRk = poly.replace('(Real.log y)', '(2 * Real.log ((2 ^ k : ℕ) : ℝ))')
upperproof = upperproof.replace('(2 * Real.log ((2 ^ k : ℕ) : ℝ) + 1) ^ 5', '(' + polyRk + ')')
upperproof = upperproof.replace('(2 * ((k : ℝ) * hi) + 1) ^ 5', '(' + poly2khi + ')')

wrapper = '''/-- A fixed-`k` dyadic interval bound with the refined-polynomial constant
checked numerically against the nine-digit bounds for `log 2`. -/
theorem piSG_le_of_interval_numeric_40 (x k a b : ℕ) {C : \u211d}
    (hk : 2 \u2264 k) (ha : 3 \u2264 a) (hab : a < b)
    (hxa : 2 ^ a \u2264 x) (hxb : x < 2 ^ b)
    (hC : fixedDyadicIntervalConstant40Upper k a b
      (6931471803 / 10000000000 : \u211d) (6931471808 / 10000000000 : \u211d) \u2264 C) :
    (piSG x : \u211d) \u2264 C * (x : \u211d) / (Real.log x) ^ 2 := by
  have hlo : (6931471803 / 10000000000 : \u211d) \u2264 Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h \u22a2
    linarith
  have hhi : Real.log 2 \u2264 (6931471808 / 10000000000 : \u211d) := by
    have h := Real.log_two_lt_d9
    norm_num at h \u22a2
    linarith
  have hlo69 : (0.69 : \u211d) \u2264 6931471803 / 10000000000 := by norm_num
  have hhi70 : (6931471808 / 10000000000 : \u211d) \u2264 0.70 := by norm_num
  exact piSG_le_of_fixed_dyadic_interval_40 x k a b hk ha hab hxa hxb
    ((fixedConstant40_le_upper k a b hk (by norm_num) hlo69 hhi70 hlo hhi).trans hC)

'''

header = '''import PsiQ2.SophieGermain.RefinedInterval
import PsiQ2.SophieGermain.SharperUpperBoundRefined

/-!
# Fixed dyadic intervals with the refined polynomial remainder (Brief 40)

The fixed-interval packaging of Brief 39, with the crude divisor error
`R\u00b2(2 log R + 1)\u2075` replaced by the refined polynomial error
`R\u00b2\u00b7Q\u2086(log R\u00b2)` of `SharpenedErrorRefined.lean`, where
`Q\u2086(x) = x\u2075/120 + 5x\u2074/24 + 5x\u00b3/3 + 5x\u00b2 + 5x + 1`.
-/

namespace PsiQ2

'''

out = header + defn + packaging + monohelp + upperdef + upperproof + wrapper + '\nend PsiQ2\n'
open('lean/PsiQ2/SophieGermain/RefinedInterval40.lean', 'w', encoding='utf-8').write(out)
print('written, bytes:', len(out))
