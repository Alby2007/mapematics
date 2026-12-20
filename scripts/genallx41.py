# Generates the Brief 41 Workstream 1 files:
#   lean/PsiQ2/SophieGermain/RefinedInterval41.lean  (numeric instances, target 59)
#   lean/PsiQ2/SophieGermain/AllX41.lean             (the 59-endpoint assembly)
import io, sys
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')

pieces = [(9,39,40),(9,40,41),(10,41,42),(10,42,44),(11,44,47),(12,47,51),
          (13,51,56),(15,56,65),(19,65,79),(23,79,99)]
T = 59

# --- instances file ---
inst = ['''import PsiQ2.SophieGermain.RefinedInterval40
import Mathlib.Tactic

/-!
Numeric instances for the Brief 41 Workstream 1 cover (cutover `2^39`,
small range `x/14 + 79/14`).  The pieces reuse the Brief 40 machinery
(`fixedDyadicIntervalConstant40Upper`, the refined-polynomial remainder);
only the intervals and the target numeral 59 are new.  Upper bounds only.
-/

namespace PsiQ2
''']
for k,a,b in pieces:
    inst.append(f'''/-- Numeric instance: the refined-polynomial constant for `(k, a, b) = ({k}, {a}, {b})`,
target numeral 59 (Brief 41 cover). -/
theorem fixedIntervalConst41_{k}_{a}_{b}_le_{T} :
    fixedDyadicIntervalConstant40Upper {k} {a} {b}
      (6931471803 / 10000000000 : ℝ) (6931471808 / 10000000000 : ℝ) ≤ ({T} : ℝ) := by
  norm_num [fixedDyadicIntervalConstant40Upper, sgRemPoly6]
''')
inst.append('end PsiQ2\n')
open('lean/PsiQ2/SophieGermain/RefinedInterval41.lean', 'w', encoding='utf-8', newline='\n').write('\n'.join(inst))
print('instances file written, count:', len(pieces))

# --- endpoints file ---
lines = []
lines.append('''import PsiQ2.SophieGermain.AllX40
import PsiQ2.SophieGermain.RefinedInterval41
import PsiQ2.SophieGermain.SmallRange210
import Mathlib.Tactic

/-!
All-`x` upper bound with the mod-210 small range at the re-optimised cutover
`2^39` (Brief 41, Workstream 1).

Brief 40 proved `piSG x ≤ x/14 + 79/14` but kept the `x/10 + 6` small range at
cutover `2^32`.  The stronger counting bound lets the cutover move up to
`2^39`, where the sieve pieces are cheaper: the uniform all-`x` constant drops
from 64 to 59 with no new mathematics beyond what Brief 40 already proved.
The cover: small range below `2^39` at cost `(39ℓ)²/14 + 79/14 ≈ 57.84`, ten
refined fixed-`k` pieces up to `2^99` (worst `(9; 40, 41)` at ≈ 58.11), and the
existing tail at 30 enlarged to 59.  Upper bounds only.
-/

namespace PsiQ2

/-- The all-`x` upper bound with constant 59, using the mod-210 small range
`piSG_le_fourteenth_add` at cutover `2^39`.  Worst fixed piece: `(9; 40, 41)`
at ≈ 58.11. -/
theorem piSG_le_59_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 59 * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases lt_or_ge x (2 ^ 39) with h0 | h0
  · exact piSG_le_of_small_range x 39 (by norm_num) (by norm_num) hx h0
      (piSG_le_fourteenth_add x) (by norm_num)
''')
prev = 'h0'
for i,(k,a,b) in enumerate(pieces):
    hn = f'h{i+1}'
    name = f'fixedIntervalConst41_{k}_{a}_{b}_le_{T}'
    lines.append(f'''  rcases lt_or_ge x (2 ^ {b}) with {hn} | {hn}
  · exact piSG_le_of_interval_numeric_40 x {k} {a} {b}
      (by norm_num) (by norm_num) (by norm_num) {prev} {hn}
      {name}

''')
    prev = hn
# tail: x >= 2^99
lines.append(f'''  exact piSG_le_const_mono (by norm_num) (piSG_le_30_of_two_pow99_le {prev})

end PsiQ2
''')
open('lean/PsiQ2/SophieGermain/AllX41.lean', 'w', encoding='utf-8', newline='\n').write(''.join(lines))
print('endpoints file written')
