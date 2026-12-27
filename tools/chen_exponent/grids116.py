# Brief 116 generator (notes §71): Lean files for the instances of Brief 102's route at other
# parameters. For an instance (alpha, beta, R, Tc) with beta = m0/R on the grid it emits
#   - the exact-margin file `ChenMargin<tag>.lean`   (grids102.emit_margin, delta tables n1/n2 steps),
#   - the grid file       `SwitchedGrid<tag>.lean`  (definitions, structural lemmas, one `norm_num`
#                                                     lemma per column, covers, densities, margin),
#   - the count and chain files.
# Every number written to Lean is an exact rational computed here from the same definitions as
# the Lean ones; Lean re-checks each with norm_num. Usage (from the repository root):
#   python3 tools/chen_exponent/grids116.py scan            # margins of the candidate beta
#   python3 tools/chen_exponent/grids116.py emit <tag> <outdir>
# `emit 1396` regenerates Theorem 41's grid at its own parameters (the check of WS0).
from fractions import Fraction as F
import math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import grids102 as g
from grids102 import q, qn, ceilq

def make(al, be, R, tc, c2):
    """Instance dict for grids102 (fields used by numerics/emit_cols) plus the derived integers.
    beta need not lie on the grid: m0 = floor(beta*R), and the last T1 column ends at beta."""
    n0 = math.floor(al * R); m0 = math.floor(be * R)
    n1 = math.ceil(be * R) - n0
    H1 = math.ceil(tc * R - 2 * m0 - n0); A1 = H1 + 1
    n2 = math.floor(tc * R / 3) - m0 + 1
    H2 = math.ceil(tc * R - 3 * m0); A2 = H2 + 1
    d = dict(al=al, be=be, tc=tc, R=R, c2=c2, n0=n0, m0=m0, n1=n1, n2=n2, H1=H1, A1=A1, H2=H2, A2=A2)
    d['a'] = lambda i: min(max(al, F(n0 + i, R)), be)
    d['b'] = lambda i, k, a: min(max(be, F(m0 + k, R)), (tc - a(i)) / 2)
    d['K'] = lambda i: (A1 - i) // 2
    d['a2'] = lambda i: min(max(be, F(m0 + i, R)), tc / 3)
    d['b2'] = lambda i, k, a2: min(max(a2(i), F(m0 + i + k, R)), (tc - a2(i)) / 2)
    d['K2'] = lambda i: (A2 - 3 * i) // 2
    return d

def fmt(x):
    x = F(x); return f"{x.numerator} / {x.denominator}" if x.denominator != 1 else f"{x.numerator}"

def register(tag, al, be, R, tc, c2):
    d = make(al, be, R, tc, c2)
    d['alS'] = fmt(al); d['beS'] = fmt(be)
    d['P'] = 'grid' + tag; d['ns'] = 'SwitchedGrid' + tag; d['dens'] = 'switchedDensity' + tag
    g.INST[tag] = d
    return d

def cells(d):
    c1 = sum(d['K'](i) for i in range(d['n1'])); c2 = sum(d['K2'](i) for i in range(d['n2']))
    return d['n1'] + d['n2'], c1 + c2

def check_structure(d):
    """The facts the generic Lean lemmas rely on, checked here in exact arithmetic."""
    al, be, R, tc = d['al'], d['be'], d['R'], d['tc']
    assert al < be and d['n0'] <= al * R < d['n0'] + 1 and d['m0'] <= be * R < d['m0'] + 1 and F(d['n0'] + d['n1'] - 1, R) < be <= F(d['n0'] + d['n1'], R)
    assert be <= tc / 3 and d['m0'] + d['n2'] - 1 <= tc * R / 3 < d['m0'] + d['n2']
    for i in range(d['n1']):                      # last row reaches the cover bound; T1 boxes have a+b <= 7/10
        a = d['a'](i); assert a + 2 * d['b'](i, d['K'](i), d['a']) >= tc
        assert d['a'](i + 1) + (tc - a) / 2 <= F(7, 10)
    for i in range(d['n2']):
        a = d['a2'](i); assert a + 2 * d['b2'](i, d['K2'](i), d['a2']) >= tc
        assert d['a2'](i + 1) + (tc - a) / 2 <= F(7, 10)
    assert d['a'](d['n1']) == be and d['a2'](0) == be and d['a2'](d['n2']) == tc / 3

def scan(al, R, tc, c2, betas):
    out = []
    for be in betas:
        d = register('scan', al, be, R, tc, c2)
        N = g.numerics('scan')
        out.append((be, float(N['gridM']), float(N['D0']), float(N['D1']), cells(d)))
    return out

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'scan':
    TC5 = F(100001, 100000)
    for name, al, c2 in (('A 13/94', F(13, 94), F(1, 100)), ('C 7/48', F(7, 48), F(0))):
        print(name)
        for be, gm, D0, D1, cc in scan(al, 750, TC5, c2, [F(m, 1000) for m in range(284, 294)]):
            lo = max((F(201, 200) - al) / 3, F(2, 5) - al, F(1, 4))
            print(f"  beta = {be} = {float(be):.5f} (numerology ok: {be >= lo}): gridM(doubled) = {gm:.7f} "
                  f"(margin units {gm/2:.7f}); D0 {D0:.6f} D1 {D1:.6f}; columns/cells {cc}")

# ------------------------------------------------------------------ the grid file
GRID_TEMPLATE = r'''import PsiQ2.SophieGermain.LowerBound.ChenMargin@TAG@
@EXTRA_IMPORT@
/-!
# Brief @BRIEF@: the density grids at `(α, β) = (@AL@, @BE@)`, resolution `1/@R@`

**Generated** by `tools/chen_exponent/grids116.py` (`emit @TAG@`); not hand-typed.
**Conditional file** for the density bounds (`siegelWalfisz_obligation`, through
`SwitchedMassGen.switchedWGen_le_gridCol`); their `_proved` forms, the grid tables and the
margin are unconditional. The cover threshold is `@TC@` (@COVERNOTE@), and every column's
last row ends exactly at `(@TC@ − aᵢ)/2`, written with `min`, so that one generic argument
covers every cell:

* **`T₁` (`j = 0`)**: columns `aᵢ = min(max(@AL@, (@N0@ + i)/@R@), @BE@)`, `i < @N1@`, covering
  `p₁ ∈ [x^{@AL@}, x^{@BE@})`; rows `min(max(@BE@, (@M0@ + k)/@R@), (@TC@ − aᵢ)/2)`, `k ⩽ Kᵢ`,
  `Kᵢ = (@A1@ − i)/2`. Grid sum `@D0F@…`, bounded by `D₀ = @D0@`.
* **`T₂` (`j = 1`)**: columns `aᵢ = min(max(@BE@, (@M0@ + i)/@R@), @TC3@)`, `i < @N2@`, covering
  `p₁ ∈ [x^{@BE@}, x^{@TC3@})`; rows `min(max(aᵢ, (@M0@ + i + k)/@R@), (@TC@ − aᵢ)/2)`, starting
  at the column's own `aᵢ`, `Kᵢ = (@A2@ − 3i)/2`. Grid sum `@D1F@…`, bounded by `D₁ = @D1@`.

The column sums are certified as rationals by `norm_num`, one lemma per column; the values
are exact rationals computed by the generator from the same definitions. Every box has
`a + b ⩽ 7/10`. @CELLS@ cells in @COLS@ columns.

`chenMarginD@TAG@_ge`: the bracket at `(@AL@, @BE@)` exceeds twice the switched part computed
with `D₀`, `D₁` by at least `@C2@` (doubled units), @BUDGET@. A constant comparison, not a
count.
-/

namespace PsiQ2.SwitchedGrid@TAG@

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen
  PsiQ2.ChenNumericsGen

/-! ### The `T₁` grid -/

/-- Columns `aᵢ = min(max(@AL@, (@N0@ + i)/@R@), @BE@)`. -/
noncomputable def @P@a (i : ℕ) : ℝ :=
  min (max (@AL@) ((@N0@ + (i : ℝ)) / @R@)) (@BE@)

/-- Rows of column `i`: `min(max(@BE@, (@M0@ + k)/@R@), (@TC@ − aᵢ)/2)`. -/
noncomputable def @P@b (i k : ℕ) : ℝ :=
  min (max (@BE@) ((@M0@ + (k : ℝ)) / @R@)) ((@TC@ - @P@a i) / 2)

/-- Column `i` of the `T₁` grid has `(@A1@ − i)/2` rows. -/
def @P@K (i : ℕ) : ℕ := (@A1@ - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def @P@Col (i : ℕ) : ℝ := ∑ k ∈ range ((@A1@ - i) / 2),
    (@P@a (i + 1) / @P@a i - 1) * (@P@b i (k + 1) / @P@b i k - 1) /
      (1 - @P@a (i + 1) - @P@b i (k + 1))

theorem @P@a_zero : @P@a 0 = @AL@ := by norm_num [@P@a, max_def, min_def]

theorem @P@a_last : @P@a @N1@ = @BE@ := by norm_num [@P@a, max_def, min_def]

theorem @P@a_ge {i : ℕ} (hi : i < @N1@) : (@N0@ + (i : ℝ)) / @R@ ≤ @P@a i := by
  have : (i : ℝ) ≤ @N1m1@ := by exact_mod_cast (by omega : i ≤ @N1m1@)
  unfold @P@a
  exact le_min (le_max_right _ _) (by linarith)

theorem @P@a_le (i : ℕ) : @P@a i ≤ @BE@ := min_le_right _ _

theorem @P@a_pos (i : ℕ) : 0 < @P@a i :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)

theorem @P@a_mono (i : ℕ) : @P@a i ≤ @P@a (i + 1) := by
  unfold @P@a; push_cast
  exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem @P@a_succ_le (i : ℕ) : @P@a (i + 1) ≤ @P@a i + 1 / @R@ := by
  unfold @P@a; push_cast
  rcases min_cases (max (@AL@ : ℝ) ((@N0@ + (i : ℝ)) / @R@)) (@BE@ : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h]
  · exact (min_le_left _ _).trans
      (max_le (by linarith [le_max_left (@AL@ : ℝ) ((@N0@ + (i : ℝ)) / @R@)])
        (by linarith [le_max_right (@AL@ : ℝ) ((@N0@ + (i : ℝ)) / @R@)]))
  · exact (min_le_right _ _).trans (by linarith)

theorem @P@b_le_cap (i k : ℕ) : @P@b i k ≤ (@TC@ - @P@a i) / 2 :=
  min_le_right _ _

theorem @P@b_pos (i k : ℕ) : 0 < @P@b i k :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by linarith [@P@a_le i])

theorem @P@b_mono (i k : ℕ) : @P@b i k ≤ @P@b i (k + 1) := by
  unfold @P@b; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem @P@b_zero (i : ℕ) : @P@b i 0 = @BE@ := by
  unfold @P@b
  simp only [Nat.cast_zero, add_zero]
  rw [max_eq_left (by norm_num)]
  exact min_eq_left (by linarith [@P@a_le i])

/-- The last row of column `i` reaches the cover bound: `@TC@ ⩽ aᵢ + 2·b_{i,Kᵢ}`. -/
theorem @P@_cap {i : ℕ} (hi : i < @N1@) :
    @TC@ ≤ @P@a i + 2 * @P@b i (@P@K i) := by
  have hK : (@H1@ : ℝ) ≤ 2 * (@P@K i : ℝ) + i := by
    have : @H1@ ≤ 2 * @P@K i + i := by unfold @P@K; omega
    exact_mod_cast this
  have ha := @P@a_ge hi
  unfold @P@b
  rcases min_cases (max (@BE@ : ℝ) ((@M0@ + (@P@K i : ℝ)) / @R@))
      ((@TC@ - @P@a i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [le_max_right (@BE@ : ℝ) ((@M0@ + (@P@K i : ℝ)) / @R@)]
  · linarith

theorem @P@_hab : ∀ i ∈ range @N1@, ∀ k ∈ range (@P@K i),
    @P@a (i + 1) + @P@b i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [@P@a_succ_le i, @P@b_le_cap i (k + 1), @P@a_le i]

/-! ### The `T₂` grid, rows per column -/

/-- Columns `aᵢ = min(max(@BE@, (@M0@ + i)/@R@), @TC3@)`. -/
noncomputable def @P@a2 (i : ℕ) : ℝ := min (max (@BE@) ((@M0@ + (i : ℝ)) / @R@)) (@TC3@)

/-- Rows of column `i`: `min(max(aᵢ, (@M0@ + i + k)/@R@), (@TC@ − aᵢ)/2)`, from the column's
own `aᵢ`. -/
noncomputable def @P@b2 (i k : ℕ) : ℝ :=
  min (max (@P@a2 i) ((@M0@ + (i : ℝ) + (k : ℝ)) / @R@)) ((@TC@ - @P@a2 i) / 2)

/-- Column `i` of the `T₂` grid has `(@A2@ − 3i)/2` rows. -/
def @P@K2 (i : ℕ) : ℕ := (@A2@ - 3 * i) / 2

/-- The column sums of the `T₂` grid. -/
noncomputable def @P@Col2 (i : ℕ) : ℝ := ∑ k ∈ range ((@A2@ - 3 * i) / 2),
    (@P@a2 (i + 1) / @P@a2 i - 1) * (@P@b2 i (k + 1) / @P@b2 i k - 1) /
      (1 - @P@a2 (i + 1) - @P@b2 i (k + 1))

theorem @P@a2_zero : @P@a2 0 = @BE@ := by norm_num [@P@a2, max_def, min_def]

theorem @P@a2_last : @P@a2 @N2@ = @TC3@ := by norm_num [@P@a2, max_def, min_def]

theorem @P@a2_le (i : ℕ) : @P@a2 i ≤ @TC3@ := min_le_right _ _

theorem @P@a2_eq {i : ℕ} (hi : i < @N2@) :
    @P@a2 i = max (@BE@) ((@M0@ + (i : ℝ)) / @R@) := by
  have : (i : ℝ) ≤ @N2m1@ := by exact_mod_cast (by omega : i ≤ @N2m1@)
  unfold @P@a2; exact min_eq_left (max_le (by norm_num) (by linarith))

theorem @P@a2_ge {i : ℕ} (hi : i < @N2@) : (@M0@ + (i : ℝ)) / @R@ ≤ @P@a2 i := by
  rw [@P@a2_eq hi]; exact le_max_right _ _

theorem @P@a2_pos (i : ℕ) : 0 < @P@a2 i :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)

theorem @P@a2_mono (i : ℕ) : @P@a2 i ≤ @P@a2 (i + 1) := by
  unfold @P@a2; push_cast
  exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem @P@a2_succ_le (i : ℕ) : @P@a2 (i + 1) ≤ @P@a2 i + 1 / @R@ := by
  unfold @P@a2; push_cast
  rcases min_cases (max (@BE@ : ℝ) ((@M0@ + (i : ℝ)) / @R@)) (@TC3@ : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h]
  · exact (min_le_left _ _).trans
      (max_le (by linarith [le_max_left (@BE@ : ℝ) ((@M0@ + (i : ℝ)) / @R@)])
        (by linarith [le_max_right (@BE@ : ℝ) ((@M0@ + (i : ℝ)) / @R@)]))
  · exact (min_le_right _ _).trans (by linarith)

theorem @P@b2_le_cap (i k : ℕ) : @P@b2 i k ≤ (@TC@ - @P@a2 i) / 2 :=
  min_le_right _ _

theorem @P@b2_pos (i k : ℕ) : 0 < @P@b2 i k :=
  lt_min (lt_of_lt_of_le (@P@a2_pos i) (le_max_left _ _)) (by linarith [@P@a2_le i])

theorem @P@b2_mono (i k : ℕ) : @P@b2 i k ≤ @P@b2 i (k + 1) := by
  unfold @P@b2; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem @P@b2_zero {i : ℕ} (hi : i < @N2@) : @P@b2 i 0 = @P@a2 i := by
  have hge := @P@a2_ge hi
  unfold @P@b2
  simp only [Nat.cast_zero, add_zero]
  rw [max_eq_left hge]
  exact min_eq_left (by linarith [@P@a2_le i])

/-- The last row of `T₂` column `i` reaches the cover bound. -/
theorem @P@_cap2 {i : ℕ} (hi : i < @N2@) :
    @TC@ ≤ @P@a2 i + 2 * @P@b2 i (@P@K2 i) := by
  have hK : (@H2@ : ℝ) ≤ 2 * (@P@K2 i : ℝ) + 3 * i := by
    have : @H2@ ≤ 2 * @P@K2 i + 3 * i := by unfold @P@K2; omega
    exact_mod_cast this
  have hge := @P@a2_ge hi
  unfold @P@b2
  rcases min_cases (max (@P@a2 i) ((@M0@ + (i : ℝ) + (@P@K2 i : ℝ)) / @R@))
      ((@TC@ - @P@a2 i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [le_max_right (@P@a2 i) ((@M0@ + (i : ℝ) + (@P@K2 i : ℝ)) / @R@)]
  · linarith

theorem @P@_hab2 : ∀ i ∈ range @N2@, ∀ k ∈ range (@P@K2 i),
    @P@a2 (i + 1) + @P@b2 i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [@P@a2_succ_le i, @P@b2_le_cap i (k + 1), @P@a2_le i]

/-! ### The column sums -/

@COLS1@
@COLS2@
@SUM1@
@SUM2@
/-! ### The covers -/

/-- **The `T₁` cover** at `(@AL@, @BE@)`: eventually every triple of `T₁` has `p₁` in a
column `i < @N1@` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover@TAG@_zero : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (@AL@) (@BE@) 0 x,
    ∃ i ∈ range @N1@, ∃ k ∈ range (@P@K i),
      t.1 ∈ piece @P@a x i ∧ t.2.1 ∈ piece (@P@b i) x k := by
  filter_upwards [@EVT@, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hz1, hy1, hy2, hN, -⟩ := mem_switchedTriplesGen_zero.mp htm
  rw [le_zGen_iff] at hz1
  rw [lt_yGen_iff] at hy1
  rw [le_yGen_iff] at hy2
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece @P@a hp1 @N1@
    (by rw [@P@a_zero]; exact hz1) (by rw [@P@a_last]; exact hy1)
  have hiN := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (@P@b i) hp2 (@P@K i)
    (by rw [@P@b_zero i]; exact hy2)
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := @FOUR@ hx1 h4 hai hcon (@P@_cap hiN)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover** at `(@AL@, @BE@)`: eventually every triple of `T₂` has `p₁` in a
column `i < @N2@` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover@TAG@_one : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (@AL@) (@BE@) 1 x,
    ∃ i ∈ range @N2@, ∃ k ∈ range (@P@K2 i),
      t.1 ∈ piece @P@a2 x i ∧ t.2.1 ∈ piece (@P@b2 i) x k := by
  filter_upwards [@EVT@, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece @P@a2 hp1 @N2@
    (by rw [@P@a2_zero]; exact hy1)
    (by
      by_contra hcon
      rw [not_lt, @P@a2_last] at hcon
      have := @FOUR@ hx1 h4 hcon (hcon.trans h12') (by norm_num)
      linarith)
  have hiN := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (@P@b2 i) hp2 (@P@K2 i)
    (by rw [@P@b2_zero hiN]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := @FOUR@ hx1 h4 hai hcon (@P@_cap2 hiN)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bounds -/

/-- The grid densities at `(@AL@, @BE@)`: `D₀ = @D0@` for `T₁` and `D₁ = @D1@` for `T₂`. -/
noncomputable def switchedDensity@TAG@ (j : Fin 2) : ℝ :=
  if j = 0 then @D0@ else @D1@

theorem switchedDensity@TAG@_nonneg (j : Fin 2) : 0 ≤ switchedDensity@TAG@ j := by
  unfold switchedDensity@TAG@; split_ifs <;> norm_num

/-- **The `T₁` mass at `(@AL@, @BE@)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₀ ⩽ (D₀ + η)·2x/log x`. -/
theorem switchedMass@TAG@_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (@AL@) (@BE@) 0 x : ℝ) ≤
      (switchedDensity@TAG@ 0 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (@AL@) (@BE@) 0 @P@a @P@b @N1@ @P@K
    (fun i _ => ⟨@P@a_pos i, @P@a_mono i⟩)
    (fun i _ k _ => ⟨@P@b_pos i k, @P@b_mono i k⟩)
    @P@_hab cover@TAG@_zero hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity@TAG@ 0 = @D0@ := by simp [switchedDensity@TAG@]
  rw [e]
  linarith [gridSum@TAG@_zero_le]

/-- **The `T₂` mass at `(@AL@, @BE@)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₁ ⩽ (D₁ + η)·2x/log x`. -/
theorem switchedMass@TAG@_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (@AL@) (@BE@) 1 x : ℝ) ≤
      (switchedDensity@TAG@ 1 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (@AL@) (@BE@) 1 @P@a2 @P@b2 @N2@
    @P@K2 (fun i _ => ⟨@P@a2_pos i, @P@a2_mono i⟩)
    (fun i _ k _ => ⟨@P@b2_pos i k, @P@b2_mono i k⟩)
    @P@_hab2 cover@TAG@_one hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity@TAG@ 1 = @D1@ := by simp [switchedDensity@TAG@]
  rw [e]
  linarith [gridSum@TAG@_one_le]

theorem switchedMass@TAG@_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (@AL@) (@BE@) j x : ℝ) ≤
      (switchedDensity@TAG@ j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass@TAG@_le_zero hSW hη
  · exact switchedMass@TAG@_le_one hSW hη

/-- `switchedMass@TAG@_le` with `siegelWalfisz_proved`. Unconditional. -/
theorem switchedMass@TAG@_le_proved (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (@AL@) (@BE@) j x : ℝ) ≤
      (switchedDensity@TAG@ j + η) * (2 * x / Real.log x) :=
  switchedMass@TAG@_le siegelWalfisz_proved j hη

/-! ### The margin with the grid densities -/

/-- **The margin with grid densities at `(@AL@, @BE@)`**: the bracket exceeds twice the
switched part with `D₀`, `D₁` in place of `δ₁`, `δ₂` by at least `@C2@` (doubled units).
Unconditional; a constant comparison, not a count. -/
theorem chenMarginD@TAG@_ge :
    @C2@ + 2 * (6 * (@AL@) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * switchedDensity@TAG@ 0 + switchedDensity@TAG@ 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (@AL@)) -
        (∫ t in (@AL@ : ℝ)..(@BE@),
          ChenMargin.sieveF0 ((499 / 1000 - t) / (@AL@)) / t) := by
  have e0 : switchedDensity@TAG@ 0 = @D0@ := by simp [switchedDensity@TAG@]
  have e1 : switchedDensity@TAG@ 1 = @D1@ := by simp [switchedDensity@TAG@]
  have hF : ChenMargin.sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact ChenMargin.sieveF0_of_le (by norm_num)
  rw [ChenMargin@TAG@.cm@TAG@_S2_eq, ChenMargin@TAG@.cm@TAG@_arg, hF, e0, e1]
  have h1 := ChenMargin@TAG@.cm@TAG@_sieveSmallF0_ge
  have h2 := ChenMargin@TAG@.cm@TAG@_log_S2_le
  have h2' : Real.log (@Q@) / (@S@) ≤ (@RS2@ : ℝ) / (@S@) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.SwitchedGrid@TAG@
'''


BLOCK = 25

def sum_text(tag, P, which, n, colname, Colname, avals, gridA, gridB, gridK, bound, label, boundf):
    """Block lemmas and the grid-sum theorem: blocks of at most BLOCK columns, joined by
    `Finset.sum_range_add`, so that no single `simp` or `linarith` call is deep."""
    starts = list(range(0, n, BLOCK)); out = []
    sums = []
    for k, st in enumerate(starts):
        L = min(BLOCK, n - st)
        B = sum(F(v) for v in avals[st:st + L]); sums.append(B)
        names = ', '.join(f"{P}_{colname}_{i}" for i in range(st, st + L))
        lhs = f"∑ x ∈ range {L}, {P}{Colname} x" if st == 0 else f"∑ x ∈ range {L}, {P}{Colname} ({st} + x)"
        simp = "simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]" if st == 0 else \
               "simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]"
        out.append(f"theorem {P}_blk{which}_{k} : {lhs} ≤ {qn(B)} := by\n  {simp}\n  linarith [{names}]\n")
    th = f"gridSum{tag}_{'zero' if which == '1' else 'one'}_le"
    body = [f"/-- **The `{label}` grid sum**: `{boundf}… ⩽ {qn(bound)}` (block sums joined with `Finset.sum_range_add`). -/",
            f"theorem {th} :",
            f"    gridSumCol {gridA} {gridB} {n} {gridK} ≤ {qn(bound)} := by",
            f"  have h : gridSumCol {gridA} {gridB} {n} {gridK} = ∑ i ∈ range {n}, {P}{Colname} i := rfl",
            "  rw [h]"]
    # prefix sums S_k = ∑ i ∈ range s_k
    ends = [min(st + BLOCK, n) for st in starts]
    for k in range(1, len(starts)):
        body.append(f"  have e{k} : ∑ i ∈ range {ends[k]}, {P}{Colname} i = ∑ i ∈ range {starts[k]}, {P}{Colname} i + "
                    f"∑ x ∈ range {ends[k] - starts[k]}, {P}{Colname} ({starts[k]} + x) :=")
        body.append(f"    Finset.sum_range_add {P}{Colname} {starts[k]} {ends[k] - starts[k]}")
    # the first block is stated on range ends[0] directly
    refs = ', '.join(f"{P}_blk{which}_{k}" for k in range(len(starts)))
    eqs = ', '.join(f"e{k}" for k in range(1, len(starts)))
    body.append(f"  linarith [{refs}" + (f", {eqs}" if eqs else "") + "]")
    assert sum(sums) <= bound
    return '\n'.join(out) + '\n' + '\n'.join(body) + '\n'

def emit_grid_file(tag, brief, covernote, evt, four, extra_import, budget):
    d = g.INST[tag]; N = g.numerics(tag); P = d['P']
    cols1 = g.emit_cols('', P, 'col', P + 'a', P + 'b', d['n1'], d['K'], d['a'], 'max_def, min_def', '', lambda i: N['c1'][i])
    cols2 = g.emit_cols('', P, 'col2', P + 'a2', P + 'b2', d['n2'], d['K2'], d['a2'], 'max_def, min_def', '2', lambda i: N['c2'][i])
    sub = {
        'TAG': tag, 'P': P, 'BRIEF': brief, 'COVERNOTE': covernote, 'EVT': evt, 'FOUR': four,
        'EXTRA_IMPORT': extra_import, 'BUDGET': budget,
        'AL': fmt(d['al']), 'BE': fmt(d['be']), 'R': str(d['R']), 'TC': fmt(d['tc']), 'TC3': fmt(d['tc'] / 3),
        'N0': str(d['n0']), 'M0': str(d['m0']), 'N1': str(d['n1']), 'N2': str(d['n2']),
        'N1m1': str(d['n1'] - 1), 'N2m1': str(d['n2'] - 1),
        'H1': str(d['H1']), 'A1': str(d['A1']), 'H2': str(d['H2']), 'A2': str(d['A2']),
        'D0': fmt(N['D0']), 'D1': fmt(N['D1']), 'D0F': f"{float(N['D0']):.7f}", 'D1F': f"{float(N['D1']):.7f}",
        'C2': fmt(d['c2']), 'CELLS': str(cells(d)[1]), 'COLS': str(cells(d)[0]),
        'Q': qn(N['Q']), 'S': qn(N['S']), 'RS2': q(N['rS2']),
        'COLS1': '\n'.join(cols1), 'COLS2': '\n'.join(cols2),
        'SUM1': sum_text(tag, P, '1', d['n1'], 'col', 'Col', N['c1'], P + 'a', P + 'b', P + 'K', N['D0'], 'T₁', f"{float(N['D0']):.7f}"),
        'SUM2': sum_text(tag, P, '2', d['n2'], 'col2', 'Col2', N['c2'], P + 'a2', P + 'b2', P + 'K2', N['D1'], 'T₂', f"{float(N['D1']):.7f}"),
    }
    t = GRID_TEMPLATE
    for k in sorted(sub, key=len, reverse=True):
        t = t.replace('@' + k + '@', sub[k])
    assert '@' not in t.replace('@[', ''), [l for l in t.split('\n') if '@' in l][:3]
    return t

# ------------------------------------------------------------------ instances and the command line
TC2001 = F(2001, 2000); TC5 = F(100001, 100000)
CFG = {
    '1396': dict(al=F(13, 96), be=F(29, 100), R=400, tc=TC2001, c2=F(1, 100), brief='102 (regenerated in Brief 116)',
                 covernote='`ChenNumericsGen`', evt='eventually_four_mul_add_three_lt_tc',
                 four='four_mul_add_three_lt_of_tc', extra_import='', budget='the full budget'),
    '1394': dict(al=F(13, 94), be=F(289, 1000), R=750, tc=TC5, c2=F(1, 100), brief='116',
                 covernote='`ChenCover5`', evt='ChenCover5.eventually_four_mul_add_three_lt_tc5',
                 four='ChenCover5.four_mul_add_three_lt_of_tc5',
                 extra_import='import PsiQ2.SophieGermain.LowerBound.ChenCover5\n',
                 budget="the full budget (Theorem 41's)"),
    '748': dict(al=F(7, 48), be=F(287, 1000), R=750, tc=TC5, c2=F(21, 10000), brief='116',
                covernote='`ChenCover5`', evt='ChenCover5.eventually_four_mul_add_three_lt_tc5',
                four='ChenCover5.four_mul_add_three_lt_of_tc5',
                extra_import='import PsiQ2.SophieGermain.LowerBound.ChenCover5\n',
                budget='`21/100` of Theorem 41\'s budget (`1/100`)'),
}

def setup(tag):
    c = CFG[tag]
    d = register(tag, c['al'], c['be'], c['R'], c['tc'], c['c2'])
    check_structure(d)
    return c, d

if __name__ == '__main__' and len(sys.argv) > 3 and sys.argv[1] == 'emit':
    tag, outdir = sys.argv[2], sys.argv[3]
    c, d = setup(tag)
    os.makedirs(outdir, exist_ok=True)
    N = g.numerics(tag)
    assert N['gridM'] >= d['c2'], (tag, float(N['gridM']))
    text = emit_grid_file(tag, c['brief'], c['covernote'], c['evt'], c['four'], c['extra_import'], c['budget'])
    open(os.path.join(outdir, f'SwitchedGrid{tag}.lean'), 'w', encoding='utf-8', newline='\n').write(text)
    print(tag, 'columns/cells', cells(d), 'D0', N['D0'], 'D1', N['D1'], 'gridM(doubled)', float(N['gridM']), 'c2', d['c2'])
    if tag != '1396':
        cS = fmt(d['c2'] / 2)                       # margin units: half the doubled budget
        M, *_ = g.exact_margin_lower(tag, 80, 20)
        print('   exact margin (80, 20 steps, lower bound)', float(M), '>=', cS)
        mtext = g.emit_margin(tag, 80, 20, cS, f'chenMargin{tag}_ge', f'ChenMargin{tag}', f'cm{tag}',
                              f'≈ {float(M):.5f} (lower bound from the step tables)')
        mtext = mtext.replace('# Brief 102:', '# Brief 116:')
        open(os.path.join(outdir, f'ChenMargin{tag}.lean'), 'w', encoding='utf-8', newline='\n').write(mtext)

# ------------------------------------------------------------------ the count and chain files
COUNT_TEMPLATE = r'''import PsiQ2.SophieGermain.LowerBound.SwitchedGrid@TAG@

/-!
# The quantitative Chen endpoint with factor size `X^{@AL@}` (Brief 116)

**Generated** by `tools/chen_exponent/grids116.py` (`emit @TAG@`). The general assembly
`ChenAssemblyGen.chenCountGen_lower_of`, instantiated at `(α, β) = (@AL@, @BE@)` with
budget `c = @CBUD@` (doubled units, so `c/(1/100) = @RHO@` and the constant is `@CDESC@`):

* the side conditions hold here: `1/10 ⩽ @AL@ ⩽ 1/6`, `θ = 499/1000 ⩽ 6α`,
  `α + β ∈ [2/5, θ]`, `1/4 ⩽ β ⩽ 1995/6000`, `α + 3β ⩾ 201/200`;
* the switched masses come from the grids of `SwitchedGrid@TAG@.lean` (`switchedMass@TAG@_le`),
  at resolution `1/@R@`, cover threshold `@TC@`, every box with `a + b ⩽ 7/10`;
* the margin `chenMarginD@TAG@_ge` (`⩾ @CBUD@`, doubled units).

**`chenCount@TAG@_lower`**: for all large `X`, at least `@CONST@ · X/(log X)²` primes
`p ∈ (X, 2X]` have `2p + 1` with at most two prime factors counted with multiplicity, every
prime factor `r` of `2p + 1` satisfying `X^{@AL@} ⩽ r`. No premises. @CNOTE@
**`X₀` is ineffective** (Siegel–Walfisz, hence Siegel's theorem).

This is Chen's argument at another parameter, as in Briefs 100 and 102, not new; the
literature's `t^{3/11}` is not reached. Nothing here concerns `2p + 1` prime; the Sophie
Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount@TAG@

open Finset Filter Real PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.ChenPositiveCount PsiQ2.ChenParamsGen PsiQ2.ChenCount
  PsiQ2.ChenAssemblyGen PsiQ2.SwitchedGrid@TAG@

open scoped Classical in
/-- **The count at `X^{@AL@}`, conditional** on `linearSieve_obligation` (GSM 203 p. 202)
and `siegelWalfisz_obligation`: for all large `X`, at least `@CONST@ · X/(log X)²` primes
`p ∈ (X, 2X]` have `2p + 1` with at most two prime factors (counted with multiplicity), every
one of them at least `X^{@AL@}`. Both obligations are proved in the library;
`chenCount@TAG@_lower` is the instance. -/
theorem chenCount@TAG@_lower_of (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      @CONST@ * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCountGen_lower_of hLS hSW (α := @AL@) (β := @BE@)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) switchedDensity@TAG@ switchedDensity@TAG@_nonneg
    (fun j η hη => switchedMass@TAG@_le hSW j hη) (c := @CBUD@) (by norm_num)
    chenMarginD@TAG@_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  ring

open scoped Classical in
/-- **The quantitative Chen endpoint for `2p + 1` with factor size `X^{@AL@}`, with no
premises.** For all large `X`, at least `@CONST@ · X/(log X)²` primes `p ∈ (X, 2X]` have
`2p + 1` a product of at most two primes (counted with multiplicity), every prime factor `r`
of `2p + 1` satisfying `X^{@AL@} ⩽ r`, where `vConst = exp(−(6/log 2 + 2 − log log 2))` and
`K = vConst·2e^γ/1600 ≈ 3.6·10⁻⁸` is the constant of `chenCount_lower` (Theorem 41).
@CNOTE@ **`X₀` is ineffective** (Siegel–Walfisz, hence Siegel's theorem). A formalisation of
Chen's argument at sifting exponent `@AL@`, not new. It says nothing about primes `p` with
`2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCount@TAG@_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    @CONST@ * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r).card : ℝ) :=
  chenCount@TAG@_lower_of linearSieve_proved siegelWalfisz_proved

open scoped Classical in
/-- **The same, with multiplicity in the statement**: `IsAlmostPrime 2 (2p + 1)` unfolded to
`2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`; `primeFactorsList` lists the prime
factors with multiplicity. No premises. -/
theorem chenCount@TAG@_lower_omega : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    @CONST@ * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount@TAG@_lower
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r) := fun p hp => by
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

open scoped Classical in
/-- The count of `chenCount@TAG@_lower` as a named definition. -/
noncomputable def chenCount@TAG@ (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r).card

open scoped Classical in
/-- `chenCount@TAG@` is the explicit filter of `chenCount@TAG@_lower`, by definition. -/
theorem chenCount@TAG@_eq (X : ℕ) :
    chenCount@TAG@ X =
      ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((@ALN@ : ℝ) / @ALD@) ≤ r).card := rfl

/-- `chenCount@TAG@_lower` for the named count. No premises. -/
theorem chenCount@TAG@_lower_named : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    @CONST@ * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount@TAG@ X :=
  chenCount@TAG@_lower

end PsiQ2.ChenCount@TAG@
'''

CHAIN_TEMPLATE = r'''import PsiQ2.SophieGermain.LowerBound.ChenCount@TAG@
import PsiQ2.SophieGermain.LowerBound.ChenChain@PREV@

/-!
# Consistency of the count at `X^{@AL@}` with the earlier counts (Brief 116)

**Generated** by `tools/chen_exponent/grids116.py` (`emit @TAG@`).

* `chenCount@TAG@_le_chenCount@PREV@`: for `X ⩾ 1`, the count at `X^{@AL@}` is at most the
  count at `X^{@PALD@}`, since `X^{@PALD@} ⩽ X^{@AL@}`;
* `chenCount@TAG@_chain`: the full chain of inclusions down to `chenCount`;
* `lower_of_@TAG@`: transfer of a lower bound along `chenCount@TAG@ ⩽ f`;
* `chenCount@PREV@_lower_of_@TAG@`: `chenCount@PREV@_lower`'s statement @PREVNOTE@;
* `exists_prime_almostPrime_two_mul_add_one_of_chenCount@TAG@`: the infinitude endpoint of
  Brief 90 re-derived from `chenCount@TAG@_lower`.

The earlier theorems are kept unchanged. No premises anywhere in this file. Nothing here
concerns `2p + 1` prime.
-/

namespace PsiQ2.ChenChain@TAG@

open Finset Real PsiQ2.MertensTwoSided PsiQ2.ChenCount PsiQ2.ChenCountExponent
  PsiQ2.ChenCountExponent2 PsiQ2.ChenCount8 PsiQ2.ChenCount1396 PsiQ2.ChenCount@PREV@ PsiQ2.ChenCount@TAG@

/-- For `X ⩾ 1`, `chenCount@TAG@ X ⩽ chenCount@PREV@ X`: a prime factor at least `X^{@AL@}` is
at least `X^{@PALD@}`. -/
theorem chenCount@TAG@_le_chenCount@PREV@ {X : ℕ} (hX : 1 ≤ X) :
    chenCount@TAG@ X ≤ chenCount@PREV@ X := by
  classical
  unfold chenCount@TAG@ chenCount@PREV@
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- **The chain of inclusions**, for `X ⩾ 1`: `chenCount@TAG@ ⩽ chenCount@PREV@ ⩽ …`. -/
theorem chenCount@TAG@_chain {X : ℕ} (hX : 1 ≤ X) :
    chenCount@TAG@ X ≤ chenCount@PREV@ X ∧ @PCHAINSTMT@ :=
  ⟨chenCount@TAG@_le_chenCount@PREV@ hX, ChenChain@PREV@.chenCount@PREV@_chain hX⟩

/-- Transfer of a lower bound along `chenCount@TAG@ ⩽ f` (for `X ⩾ 1`), at the constant of
`chenCount@TAG@_lower`. -/
theorem lower_of_@TAG@ {f : ℕ → ℕ} (hf : ∀ X : ℕ, 1 ≤ X → chenCount@TAG@ X ≤ f X) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      @CONST@ * (X : ℝ) /
        Real.log X ^ 2 ≤ f X := by
  obtain ⟨X₀, h⟩ := chenCount@TAG@_lower_named
  exact ⟨max X₀ 1, fun X hX => le_trans (h X (le_trans (le_max_left _ _) hX))
    (by exact_mod_cast hf X (le_trans (le_max_right _ _) hX))⟩

/-- `chenCount@PREV@_lower`'s statement @PREVNOTE@, from `chenCount@TAG@_lower`. The earlier
theorem is kept unchanged. No premises. -/
theorem chenCount@PREV@_lower_of_@TAG@ : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    @CONST@ * (X : ℝ) /
      Real.log X ^ 2 ≤ chenCount@PREV@ X :=
  lower_of_@TAG@ fun _ hX => chenCount@TAG@_le_chenCount@PREV@ hX

/-- **Consistency**: the infinitude endpoint `exists_prime_almostPrime_two_mul_add_one`
(Brief 90), re-derived from `chenCount@TAG@_lower`; the Brief 90 theorem is kept unchanged. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_chenCount@TAG@ :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  intro P₀
  obtain ⟨X₀, h⟩ := chenCount@TAG@_lower_named
  set X := max X₀ (P₀ + 2) with hXdef
  have hb := h X (le_max_left _ _)
  have hX2 : (2 : ℝ) ≤ X := by
    have : 2 ≤ X := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast this
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hpos : 0 < @CONST@ * (X : ℝ) /
      Real.log X ^ 2 := by
    have := vConst_pos
    exact div_pos (by positivity) (pow_pos hL 2)
  have hc : 0 < chenCount@TAG@ X := by exact_mod_cast lt_of_lt_of_le hpos hb
  classical
  rw [chenCount@TAG@_eq] at hc
  obtain ⟨p, hp⟩ := card_pos.mp hc
  simp only [mem_filter, mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2.1⟩

end PsiQ2.ChenChain@TAG@
'''

KCONST = "vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600"
CHAIN_DEFS = {
    '1394': dict(prev='1396', ALN='13', ALD='94', al='13 / 94', pal='13/96', palN='13/96',
                 const=KCONST, cbud='1 / 100', rho='1', cdesc="exactly Theorem 41's `K`",
                 cnote="The constant is Theorem 41's `K`: this is a larger exponent at the same constant.",
                 prevnote="(Theorem 41, `X^{13/96}`) re-derived with the same constant `K`",
                 pchain='chenCount1396 X ≤ chenCount8 X ∧ chenCount8 X ≤ chenCountExp2 X ∧\n      chenCountExp2 X ≤ chenCountExp X ∧ chenCountExp X ≤ chenCountRough X ∧\n        chenCountRough X ≤ chenCount X'),
    '748': dict(prev='1394', ALN='7', ALD='48', al='7 / 48', pal='13/94', palN='13/94',
                const="21 / 100 * (" + KCONST + ")", cbud='21 / 10000', rho='21/100', cdesc="`(21/100)·K` with `K` Theorem 41's constant",
                cnote="The constant is **`(21/100)·K`, smaller than Theorem 41's `K`**: this trades constant for exponent.",
                prevnote="(`X^{13/94}`, constant `K`) is not recovered from it: the constant here is `(21/100)·K`; what is re-derived is the count with that smaller constant",
                pchain='chenCount1394 X ≤ chenCount1396 X ∧ chenCount1396 X ≤ chenCount8 X ∧\n      chenCount8 X ≤ chenCountExp2 X ∧ chenCountExp2 X ≤ chenCountExp X ∧\n        chenCountExp X ≤ chenCountRough X ∧ chenCountRough X ≤ chenCount X'),
}

def emit_count_chain(tag):
    c = CHAIN_DEFS[tag]; d = g.INST[tag]
    sub = {'TAG': tag, 'PREV': c['prev'], 'AL': c['al'], 'BE': fmt(d['be']), 'ALN': c['ALN'], 'ALD': c['ALD'],
           'R': str(d['R']), 'TC': fmt(d['tc']), 'CBUD': c['cbud'], 'RHO': c['rho'], 'CDESC': c['cdesc'],
           'CONST': c['const'], 'CNOTE': c['cnote'], 'PALD': c['pal'], 'PREVNOTE': c['prevnote'],
           'PCHAINSTMT': c['pchain']}
    out = []
    for T in (COUNT_TEMPLATE, CHAIN_TEMPLATE):
        t = T
        for k in sorted(sub, key=len, reverse=True):
            t = t.replace('@' + k + '@', sub[k])
        assert '@' not in t, [l for l in t.split('\n') if '@' in l][:3]
        out.append(t)
    return out

if __name__ == '__main__' and len(sys.argv) > 3 and sys.argv[1] == 'emit' and sys.argv[2] in CHAIN_DEFS:
    tag, outdir = sys.argv[2], sys.argv[3]
    ct, ch = emit_count_chain(tag)
    open(os.path.join(outdir, f'ChenCount{tag}.lean'), 'w', encoding='utf-8', newline='\n').write(ct)
    open(os.path.join(outdir, f'ChenChain{tag}.lean'), 'w', encoding='utf-8', newline='\n').write(ch)
    print('   wrote ChenCount%s.lean, ChenChain%s.lean' % (tag, tag))
