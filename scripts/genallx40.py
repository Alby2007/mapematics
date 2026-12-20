# Generates the 13 numeric instances (appended to RefinedInterval40.lean before
# 'end PsiQ2') and the endpoints file AllX40.lean.
import io, sys
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')

pieces = [(7,32,33),(7,33,34),(7,34,35),(8,35,36),(8,36,38),(9,38,40),(9,40,42),
          (10,42,46),(11,46,51),(13,51,59),(16,59,72),(21,72,95),(22,95,99)]

# --- instances ---
inst = []
for k,a,b in pieces:
    name = f'fixedIntervalConst40_{k}_{a}_{b}_le_64'
    inst.append(f'''/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = ({k}, {a}, {b})`. -/
theorem {name} :
    fixedDyadicIntervalConstant40Upper {k} {a} {b}
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (64 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]
''')
insttext = '\n'.join(inst)

path = 'lean/PsiQ2/SophieGermain/RefinedInterval40.lean'
src = open(path, encoding='utf-8').read()
assert 'fixedIntervalConst40_' not in src
src = src.replace('\nend PsiQ2\n', '\n' + insttext + '\nend PsiQ2\n')
open(path, 'w', encoding='utf-8').write(src)
print('instances added, count:', len(pieces))

# --- endpoints file ---
lines = []
lines.append('''import PsiQ2.SophieGermain.AllX
import PsiQ2.SophieGermain.RefinedInterval40
import Mathlib.Tactic

/-!
All-`x` upper bounds with the refined polynomial remainder (Brief 40).

The refined divisor remainder `S\u2086(y) \u2264 y\u00b7Q\u2086(log y)` of
`SharpenedErrorRefined.lean` lowers every fixed-interval constant, so the
uniform all-`x` constant drops from 84 (Brief 39) to 64.  The cover: small-range
counting below `2^32`, thirteen refined fixed-`k` pieces up to `2^99`, and the
existing tail.  Upper bounds only.
-/

namespace PsiQ2
''')

# main endpoint assembly
lines.append('''
/-- The all-`x` upper bound with constant 64, using the refined polynomial
remainder of Brief 40.  Worst fixed piece: `(7; 34, 35)` at \u2248 63.84. -/
theorem piSG_le_64_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 64 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 32) with h0 | h0
  · exact piSG_le_of_small_range_tenth x 32 hx h0 (by norm_num)
''')
prev = 'h0'
for i,(k,a,b) in enumerate(pieces):
    hn = f'h{i+1}'
    name = f'fixedIntervalConst40_{k}_{a}_{b}_le_64'
    lines.append(f'''  rcases lt_or_ge x (2 ^ {b}) with {hn} | {hn}
  · exact piSG_le_of_interval_numeric_40 x {k} {a} {b}
      (by norm_num) (by norm_num) (by norm_num) {prev} {hn}
      {name}
''')
    prev = hn
lines.append('''  exact piSG_le_const_mono (by norm_num) (piSG_le_40_of_two_pow99_le ''' + prev + ''')

/-- Intermediate round constant 70, immediate from the 64 cover. -/
theorem piSG_le_70_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 70 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_64_of_two_le hx)

/-- Intermediate round constant 80, immediate from the 64 cover. -/
theorem piSG_le_80_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 80 * (x : ℝ) / (Real.log x) ^ 2 :=
  piSG_le_const_mono (by norm_num) (piSG_le_64_of_two_le hx)

end PsiQ2
''')

out = '\n'.join(lines)
open('lean/PsiQ2/SophieGermain/AllX40.lean', 'w', encoding='utf-8').write(out)
print('AllX40 written, bytes:', len(out))
