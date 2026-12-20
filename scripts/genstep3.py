# Adds the 30-cover instances to RefinedInterval40.lean and the new x>=2^99
# endpoint to RefinedTail.lean.
import io, sys
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')

pieces = [(32,99,100),(33,100,102),(34,102,105),(35,105,108),(37,108,113),
          (39,113,120),(42,120,129),(46,129,142),(52,142,160)]

inst = []
for k,a,b in pieces:
    name = f'fixedIntervalConst40_{k}_{a}_{b}_le_30'
    inst.append(f'''/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = ({k}, {a}, {b})`. -/
theorem {name} :
    fixedDyadicIntervalConstant40Upper {k} {a} {b}
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ (30 : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]
''')
insttext = '\n'.join(inst)

path = 'lean/PsiQ2/SophieGermain/RefinedInterval40.lean'
src = open(path, encoding='utf-8').read()
assert 'fixedIntervalConst40_32_99_100_le_30' not in src
src = src.replace('\nend PsiQ2\n', '\n' + insttext + '\nend PsiQ2\n')
open(path, 'w', encoding='utf-8').write(src)
print('30-cover instances added:', len(pieces))

# endpoint in RefinedTail.lean
path2 = 'lean/PsiQ2/SophieGermain/RefinedTail.lean'
s2 = open(path2, encoding='utf-8').read()
lines = []
lines.append('''
/-- The large-range endpoint with constant 30 from `2^99`: refined-polynomial
fixed pieces inside `[2^99, 2^160)` and the refined `2^160` tail at 28.
Parallel to `piSG_le_40_of_two_pow99_le`, which is unchanged. -/
theorem piSG_le_30_of_two_pow99_le {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (piSG x : ℝ) ≤ 30 * (x : ℝ) / (Real.log x) ^ 2 := by
''')
prev = 'hx'
widths = [100,102,105,108,113,120,129,142,160]
for i,(k,a,b) in enumerate(pieces):
    hn = f'h{i+1}'
    name = f'fixedIntervalConst40_{k}_{a}_{b}_le_30'
    lines.append(f'''  rcases lt_or_ge x (2 ^ {b}) with {hn} | {hn}
  · exact piSG_le_of_interval_numeric_40 x {k} {a} {b}
      (by norm_num) (by norm_num) (by norm_num) {prev} {hn}
      {name}
''')
    prev = hn
lines.append('''  exact piSG_le_const_mono (by norm_num) (piSG_le_28_of_two_pow160_le ''' + prev + ''')
''')
ep = '\n'.join(lines)
s2 = s2.replace('\nend PsiQ2\n', ep + '\nend PsiQ2\n')
open(path2, 'w', encoding='utf-8').write(s2)
print('30 endpoint added to RefinedTail')
