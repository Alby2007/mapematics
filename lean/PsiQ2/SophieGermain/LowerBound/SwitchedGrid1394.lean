import PsiQ2.SophieGermain.LowerBound.ChenMargin1394
import PsiQ2.SophieGermain.LowerBound.ChenCover5

/-!
# Brief 116: the density grids at `(α, β) = (13 / 94, 289 / 1000)`, resolution `1/750`

**Generated** by `tools/chen_exponent/grids116.py` (`emit 1394`); not hand-typed.
**Conditional file** for the density bounds (`siegelWalfisz_obligation`, through
`SwitchedMassGen.switchedWGen_le_gridCol`); their `_proved` forms, the grid tables and the
margin are unconditional. The cover threshold is `100001 / 100000` (`ChenCover5`), and every column's
last row ends exactly at `(100001 / 100000 − aᵢ)/2`, written with `min`, so that one generic argument
covers every cell:

* **`T₁` (`j = 0`)**: columns `aᵢ = min(max(13 / 94, (103 + i)/750), 289 / 1000)`, `i < 114`, covering
  `p₁ ∈ [x^{13 / 94}, x^{289 / 1000})`; rows `min(max(289 / 1000, (216 + k)/750), (100001 / 100000 − aᵢ)/2)`, `k ⩽ Kᵢ`,
  `Kᵢ = (217 − i)/2`. Grid sum `0.5194125…`, bounded by `D₀ = 41553 / 80000`.
* **`T₂` (`j = 1`)**: columns `aᵢ = min(max(289 / 1000, (216 + i)/750), 100001 / 300000)`, `i < 35`, covering
  `p₁ ∈ [x^{289 / 1000}, x^{100001 / 300000})`; rows `min(max(aᵢ, (216 + i + k)/750), (100001 / 100000 − aᵢ)/2)`, starting
  at the column's own `aᵢ`, `Kᵢ = (104 − 3i)/2`. Grid sum `0.0418566…`, bounded by `D₁ = 209283 / 5000000`.

The column sums are certified as rationals by `norm_num`, one lemma per column; the values
are exact rationals computed by the generator from the same definitions. Every box has
`a + b ⩽ 7/10`. 10039 cells in 149 columns.

`chenMarginD1394_ge`: the bracket at `(13 / 94, 289 / 1000)` exceeds twice the switched part computed
with `D₀`, `D₁` by at least `1 / 100` (doubled units), the full budget (Theorem 41's). A constant comparison, not a
count.
-/

namespace PsiQ2.SwitchedGrid1394

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen
  PsiQ2.ChenNumericsGen

/-! ### The `T₁` grid -/

/-- Columns `aᵢ = min(max(13 / 94, (103 + i)/750), 289 / 1000)`. -/
noncomputable def grid1394a (i : ℕ) : ℝ :=
  min (max (13 / 94) ((103 + (i : ℝ)) / 750)) (289 / 1000)

/-- Rows of column `i`: `min(max(289 / 1000, (216 + k)/750), (100001 / 100000 − aᵢ)/2)`. -/
noncomputable def grid1394b (i k : ℕ) : ℝ :=
  min (max (289 / 1000) ((216 + (k : ℝ)) / 750)) ((100001 / 100000 - grid1394a i) / 2)

/-- Column `i` of the `T₁` grid has `(217 − i)/2` rows. -/
def grid1394K (i : ℕ) : ℕ := (217 - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def grid1394Col (i : ℕ) : ℝ := ∑ k ∈ range ((217 - i) / 2),
    (grid1394a (i + 1) / grid1394a i - 1) * (grid1394b i (k + 1) / grid1394b i k - 1) /
      (1 - grid1394a (i + 1) - grid1394b i (k + 1))

theorem grid1394a_zero : grid1394a 0 = 13 / 94 := by norm_num [grid1394a, max_def, min_def]

theorem grid1394a_last : grid1394a 114 = 289 / 1000 := by norm_num [grid1394a, max_def, min_def]

theorem grid1394a_ge {i : ℕ} (hi : i < 114) : (103 + (i : ℝ)) / 750 ≤ grid1394a i := by
  have : (i : ℝ) ≤ 113 := by exact_mod_cast (by omega : i ≤ 113)
  unfold grid1394a
  exact le_min (le_max_right _ _) (by linarith)

theorem grid1394a_le (i : ℕ) : grid1394a i ≤ 289 / 1000 := min_le_right _ _

theorem grid1394a_pos (i : ℕ) : 0 < grid1394a i :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)

theorem grid1394a_mono (i : ℕ) : grid1394a i ≤ grid1394a (i + 1) := by
  unfold grid1394a; push_cast
  exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid1394a_succ_le (i : ℕ) : grid1394a (i + 1) ≤ grid1394a i + 1 / 750 := by
  unfold grid1394a; push_cast
  rcases min_cases (max (13 / 94 : ℝ) ((103 + (i : ℝ)) / 750)) (289 / 1000 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h]
  · exact (min_le_left _ _).trans
      (max_le (by linarith [le_max_left (13 / 94 : ℝ) ((103 + (i : ℝ)) / 750)])
        (by linarith [le_max_right (13 / 94 : ℝ) ((103 + (i : ℝ)) / 750)]))
  · exact (min_le_right _ _).trans (by linarith)

theorem grid1394b_le_cap (i k : ℕ) : grid1394b i k ≤ (100001 / 100000 - grid1394a i) / 2 :=
  min_le_right _ _

theorem grid1394b_pos (i k : ℕ) : 0 < grid1394b i k :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by linarith [grid1394a_le i])

theorem grid1394b_mono (i k : ℕ) : grid1394b i k ≤ grid1394b i (k + 1) := by
  unfold grid1394b; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid1394b_zero (i : ℕ) : grid1394b i 0 = 289 / 1000 := by
  unfold grid1394b
  simp only [Nat.cast_zero, add_zero]
  rw [max_eq_left (by norm_num)]
  exact min_eq_left (by linarith [grid1394a_le i])

/-- The last row of column `i` reaches the cover bound: `100001 / 100000 ⩽ aᵢ + 2·b_{i,Kᵢ}`. -/
theorem grid1394_cap {i : ℕ} (hi : i < 114) :
    100001 / 100000 ≤ grid1394a i + 2 * grid1394b i (grid1394K i) := by
  have hK : (216 : ℝ) ≤ 2 * (grid1394K i : ℝ) + i := by
    have : 216 ≤ 2 * grid1394K i + i := by unfold grid1394K; omega
    exact_mod_cast this
  have ha := grid1394a_ge hi
  unfold grid1394b
  rcases min_cases (max (289 / 1000 : ℝ) ((216 + (grid1394K i : ℝ)) / 750))
      ((100001 / 100000 - grid1394a i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [le_max_right (289 / 1000 : ℝ) ((216 + (grid1394K i : ℝ)) / 750)]
  · linarith

theorem grid1394_hab : ∀ i ∈ range 114, ∀ k ∈ range (grid1394K i),
    grid1394a (i + 1) + grid1394b i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [grid1394a_succ_le i, grid1394b_le_cap i (k + 1), grid1394a_le i]

/-! ### The `T₂` grid, rows per column -/

/-- Columns `aᵢ = min(max(289 / 1000, (216 + i)/750), 100001 / 300000)`. -/
noncomputable def grid1394a2 (i : ℕ) : ℝ := min (max (289 / 1000) ((216 + (i : ℝ)) / 750)) (100001 / 300000)

/-- Rows of column `i`: `min(max(aᵢ, (216 + i + k)/750), (100001 / 100000 − aᵢ)/2)`, from the column's
own `aᵢ`. -/
noncomputable def grid1394b2 (i k : ℕ) : ℝ :=
  min (max (grid1394a2 i) ((216 + (i : ℝ) + (k : ℝ)) / 750)) ((100001 / 100000 - grid1394a2 i) / 2)

/-- Column `i` of the `T₂` grid has `(104 − 3i)/2` rows. -/
def grid1394K2 (i : ℕ) : ℕ := (104 - 3 * i) / 2

/-- The column sums of the `T₂` grid. -/
noncomputable def grid1394Col2 (i : ℕ) : ℝ := ∑ k ∈ range ((104 - 3 * i) / 2),
    (grid1394a2 (i + 1) / grid1394a2 i - 1) * (grid1394b2 i (k + 1) / grid1394b2 i k - 1) /
      (1 - grid1394a2 (i + 1) - grid1394b2 i (k + 1))

theorem grid1394a2_zero : grid1394a2 0 = 289 / 1000 := by norm_num [grid1394a2, max_def, min_def]

theorem grid1394a2_last : grid1394a2 35 = 100001 / 300000 := by norm_num [grid1394a2, max_def, min_def]

theorem grid1394a2_le (i : ℕ) : grid1394a2 i ≤ 100001 / 300000 := min_le_right _ _

theorem grid1394a2_eq {i : ℕ} (hi : i < 35) :
    grid1394a2 i = max (289 / 1000) ((216 + (i : ℝ)) / 750) := by
  have : (i : ℝ) ≤ 34 := by exact_mod_cast (by omega : i ≤ 34)
  unfold grid1394a2; exact min_eq_left (max_le (by norm_num) (by linarith))

theorem grid1394a2_ge {i : ℕ} (hi : i < 35) : (216 + (i : ℝ)) / 750 ≤ grid1394a2 i := by
  rw [grid1394a2_eq hi]; exact le_max_right _ _

theorem grid1394a2_pos (i : ℕ) : 0 < grid1394a2 i :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)

theorem grid1394a2_mono (i : ℕ) : grid1394a2 i ≤ grid1394a2 (i + 1) := by
  unfold grid1394a2; push_cast
  exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid1394a2_succ_le (i : ℕ) : grid1394a2 (i + 1) ≤ grid1394a2 i + 1 / 750 := by
  unfold grid1394a2; push_cast
  rcases min_cases (max (289 / 1000 : ℝ) ((216 + (i : ℝ)) / 750)) (100001 / 300000 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h]
  · exact (min_le_left _ _).trans
      (max_le (by linarith [le_max_left (289 / 1000 : ℝ) ((216 + (i : ℝ)) / 750)])
        (by linarith [le_max_right (289 / 1000 : ℝ) ((216 + (i : ℝ)) / 750)]))
  · exact (min_le_right _ _).trans (by linarith)

theorem grid1394b2_le_cap (i k : ℕ) : grid1394b2 i k ≤ (100001 / 100000 - grid1394a2 i) / 2 :=
  min_le_right _ _

theorem grid1394b2_pos (i k : ℕ) : 0 < grid1394b2 i k :=
  lt_min (lt_of_lt_of_le (grid1394a2_pos i) (le_max_left _ _)) (by linarith [grid1394a2_le i])

theorem grid1394b2_mono (i k : ℕ) : grid1394b2 i k ≤ grid1394b2 i (k + 1) := by
  unfold grid1394b2; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid1394b2_zero {i : ℕ} (hi : i < 35) : grid1394b2 i 0 = grid1394a2 i := by
  have hge := grid1394a2_ge hi
  unfold grid1394b2
  simp only [Nat.cast_zero, add_zero]
  rw [max_eq_left hge]
  exact min_eq_left (by linarith [grid1394a2_le i])

/-- The last row of `T₂` column `i` reaches the cover bound. -/
theorem grid1394_cap2 {i : ℕ} (hi : i < 35) :
    100001 / 100000 ≤ grid1394a2 i + 2 * grid1394b2 i (grid1394K2 i) := by
  have hK : (103 : ℝ) ≤ 2 * (grid1394K2 i : ℝ) + 3 * i := by
    have : 103 ≤ 2 * grid1394K2 i + 3 * i := by unfold grid1394K2; omega
    exact_mod_cast this
  have hge := grid1394a2_ge hi
  unfold grid1394b2
  rcases min_cases (max (grid1394a2 i) ((216 + (i : ℝ) + (grid1394K2 i : ℝ)) / 750))
      ((100001 / 100000 - grid1394a2 i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [le_max_right (grid1394a2 i) ((216 + (i : ℝ) + (grid1394K2 i : ℝ)) / 750)]
  · linarith

theorem grid1394_hab2 : ∀ i ∈ range 35, ∀ k ∈ range (grid1394K2 i),
    grid1394a2 (i + 1) + grid1394b2 i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [grid1394a2_succ_le i, grid1394b2_le_cap i (k + 1), grid1394a2_le i]

/-! ### The column sums -/

theorem grid1394_col_0 : grid1394Col 0 ≤ 17 / 8000 := by
  have h0 : grid1394a 0 = (13 / 94 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 1 = (52 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_1 : grid1394Col 1 ≤ 1534641 / 200000000 := by
  have h0 : grid1394a 1 = (52 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 2 = (7 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_2 : grid1394Col 2 ≤ 7585947 / 1000000000 := by
  have h0 : grid1394a 2 = (7 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 3 = (53 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_3 : grid1394Col 3 ≤ 7500337 / 1000000000 := by
  have h0 : grid1394a 3 = (53 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 4 = (107 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_4 : grid1394Col 4 ≤ 7416119 / 1000000000 := by
  have h0 : grid1394a 4 = (107 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 5 = (18 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_5 : grid1394Col 5 ≤ 366673 / 50000000 := by
  have h0 : grid1394a 5 = (18 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 6 = (109 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_6 : grid1394Col 6 ≤ 453257 / 62500000 := by
  have h0 : grid1394a 6 = (109 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 7 = (11 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_7 : grid1394Col 7 ≤ 3586121 / 500000000 := by
  have h0 : grid1394a 7 = (11 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 8 = (37 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_8 : grid1394Col 8 ≤ 3546803 / 500000000 := by
  have h0 : grid1394a 8 = (37 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 9 = (56 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_9 : grid1394Col 9 ≤ 3508187 / 500000000 := by
  have h0 : grid1394a 9 = (56 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 10 = (113 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_10 : grid1394Col 10 ≤ 433769 / 62500000 := by
  have h0 : grid1394a 10 = (113 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 11 = (19 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_11 : grid1394Col 11 ≤ 6865567 / 1000000000 := by
  have h0 : grid1394a 11 = (19 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 12 = (23 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_12 : grid1394Col 12 ≤ 6791927 / 1000000000 := by
  have h0 : grid1394a 12 = (23 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 13 = (58 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_13 : grid1394Col 13 ≤ 3359777 / 500000000 := by
  have h0 : grid1394a 13 = (58 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 14 = (39 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_14 : grid1394Col 14 ≤ 6648217 / 1000000000 := by
  have h0 : grid1394a 14 = (39 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 15 = (59 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_15 : grid1394Col 15 ≤ 3289043 / 500000000 := by
  have h0 : grid1394a 15 = (59 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 16 = (119 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_16 : grid1394Col 16 ≤ 6508933 / 1000000000 := by
  have h0 : grid1394a 16 = (119 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 17 = (4 / 25 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_17 : grid1394Col 17 ≤ 6440929 / 1000000000 := by
  have h0 : grid1394a 17 = (4 / 25 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 18 = (121 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_18 : grid1394Col 18 ≤ 796731 / 125000000 := by
  have h0 : grid1394a 18 = (121 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 19 = (61 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_19 : grid1394Col 19 ≤ 788483 / 125000000 := by
  have h0 : grid1394a 19 = (61 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 20 = (41 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_20 : grid1394Col 20 ≤ 6242753 / 1000000000 := by
  have h0 : grid1394a 20 = (41 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 21 = (62 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_21 : grid1394Col 21 ≤ 48271 / 7812500 := by
  have h0 : grid1394a 21 = (62 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 22 = (1 / 6 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_22 : grid1394Col 22 ≤ 122309 / 20000000 := by
  have h0 : grid1394a 22 = (1 / 6 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 23 = (21 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_23 : grid1394Col 23 ≤ 605321 / 100000000 := by
  have h0 : grid1394a 23 = (21 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 24 = (127 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_24 : grid1394Col 24 ≤ 5991753 / 1000000000 := by
  have h0 : grid1394a 24 = (127 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 25 = (64 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_25 : grid1394Col 25 ≤ 949 / 160000 := by
  have h0 : grid1394a 25 = (64 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 26 = (43 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_26 : grid1394Col 26 ≤ 45871 / 7812500 := by
  have h0 : grid1394a 26 = (43 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 27 = (13 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_27 : grid1394Col 27 ≤ 36329 / 6250000 := by
  have h0 : grid1394a 27 = (13 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 28 = (131 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_28 : grid1394Col 28 ≤ 5754493 / 1000000000 := by
  have h0 : grid1394a 28 = (131 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 29 = (22 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_29 : grid1394Col 29 ≤ 5697221 / 1000000000 := by
  have h0 : grid1394a 29 = (22 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 30 = (133 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_30 : grid1394Col 30 ≤ 2820307 / 500000000 := by
  have h0 : grid1394a 30 = (133 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 31 = (67 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_31 : grid1394Col 31 ≤ 1396211 / 250000000 := by
  have h0 : grid1394a 31 = (67 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 32 = (9 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_32 : grid1394Col 32 ≤ 1105941 / 200000000 := by
  have h0 : grid1394a 32 = (9 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 33 = (68 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_33 : grid1394Col 33 ≤ 547537 / 100000000 := by
  have h0 : grid1394a 33 = (68 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 34 = (137 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_34 : grid1394Col 34 ≤ 5421631 / 1000000000 := by
  have h0 : grid1394a 34 = (137 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 35 = (23 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_35 : grid1394Col 35 ≤ 671083 / 125000000 := by
  have h0 : grid1394a 35 = (23 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 36 = (139 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_36 : grid1394Col 36 ≤ 664533 / 125000000 := by
  have h0 : grid1394a 36 = (139 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 37 = (14 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_37 : grid1394Col 37 ≤ 1316151 / 250000000 := by
  have h0 : grid1394a 37 = (14 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 38 = (47 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_38 : grid1394Col 38 ≤ 5213481 / 1000000000 := by
  have h0 : grid1394a 38 = (47 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 39 = (71 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_39 : grid1394Col 39 ≤ 516307 / 100000000 := by
  have h0 : grid1394a 39 = (71 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 40 = (143 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_40 : grid1394Col 40 ≤ 5113169 / 1000000000 := by
  have h0 : grid1394a 40 = (143 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 41 = (24 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_41 : grid1394Col 41 ≤ 5063951 / 1000000000 := by
  have h0 : grid1394a 41 = (24 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 42 = (29 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_42 : grid1394Col 42 ≤ 2507609 / 500000000 := by
  have h0 : grid1394a 42 = (29 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 43 = (73 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_43 : grid1394Col 43 ≤ 2483571 / 500000000 := by
  have h0 : grid1394a 43 = (73 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 44 = (49 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_44 : grid1394Col 44 ≤ 196781 / 40000000 := by
  have h0 : grid1394a 44 = (49 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 45 = (74 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_45 : grid1394Col 45 ≤ 2436271 / 500000000 := by
  have h0 : grid1394a 45 = (74 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 46 = (149 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_46 : grid1394Col 46 ≤ 965199 / 200000000 := by
  have h0 : grid1394a 46 = (149 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 47 = (1 / 5 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_47 : grid1394Col 47 ≤ 4780057 / 1000000000 := by
  have h0 : grid1394a 47 = (1 / 5 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 48 = (151 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_48 : grid1394Col 48 ≤ 2367267 / 500000000 := by
  have h0 : grid1394a 48 = (151 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 49 = (76 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_49 : grid1394Col 49 ≤ 4689597 / 1000000000 := by
  have h0 : grid1394a 49 = (76 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 50 = (51 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_50 : grid1394Col 50 ≤ 2322527 / 500000000 := by
  have h0 : grid1394a 50 = (51 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 51 = (77 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_51 : grid1394Col 51 ≤ 4601077 / 1000000000 := by
  have h0 : grid1394a 51 = (77 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 52 = (31 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_52 : grid1394Col 52 ≤ 4557473 / 1000000000 := by
  have h0 : grid1394a 52 = (31 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 53 = (26 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_53 : grid1394Col 53 ≤ 902883 / 200000000 := by
  have h0 : grid1394a 53 = (26 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 54 = (157 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_54 : grid1394Col 54 ≤ 4471711 / 1000000000 := by
  have h0 : grid1394a 54 = (157 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 55 = (79 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_55 : grid1394Col 55 ≤ 885907 / 200000000 := by
  have h0 : grid1394a 55 = (79 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 56 = (53 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_56 : grid1394Col 56 ≤ 2193847 / 500000000 := by
  have h0 : grid1394a 56 = (53 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 57 = (16 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_57 : grid1394Col 57 ≤ 2173181 / 500000000 := by
  have h0 : grid1394a 57 = (16 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 58 = (161 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_58 : grid1394Col 58 ≤ 4305349 / 1000000000 := by
  have h0 : grid1394a 58 = (161 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 59 = (27 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_59 : grid1394Col 59 ≤ 1066207 / 250000000 := by
  have h0 : grid1394a 59 = (27 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 60 = (163 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_60 : grid1394Col 60 ≤ 4224609 / 1000000000 := by
  have h0 : grid1394a 60 = (163 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 61 = (82 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_61 : grid1394Col 61 ≤ 2092433 / 500000000 := by
  have h0 : grid1394a 61 = (82 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 62 = (11 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_62 : grid1394Col 62 ≤ 16193 / 3906250 := by
  have h0 : grid1394a 62 = (11 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 63 = (83 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_63 : grid1394Col 63 ≤ 4106411 / 1000000000 := by
  have h0 : grid1394a 63 = (83 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 64 = (167 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_64 : grid1394Col 64 ≤ 813537 / 200000000 := by
  have h0 : grid1394a 64 = (167 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 65 = (28 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_65 : grid1394Col 65 ≤ 1007351 / 250000000 := by
  have h0 : grid1394a 65 = (28 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 66 = (169 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_66 : grid1394Col 66 ≤ 199569 / 50000000 := by
  have h0 : grid1394a 66 = (169 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 67 = (17 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_67 : grid1394Col 67 ≤ 1976893 / 500000000 := by
  have h0 : grid1394a 67 = (17 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 68 = (57 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_68 : grid1394Col 68 ≤ 979109 / 250000000 := by
  have h0 : grid1394a 68 = (57 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 69 = (86 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_69 : grid1394Col 69 ≤ 1939751 / 500000000 := by
  have h0 : grid1394a 69 = (86 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 70 = (173 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_70 : grid1394Col 70 ≤ 3842799 / 1000000000 := by
  have h0 : grid1394a 70 = (173 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 71 = (29 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_71 : grid1394Col 71 ≤ 7613 / 2000000 := by
  have h0 : grid1394a 71 = (29 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 72 = (7 / 30 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_72 : grid1394Col 72 ≤ 3770419 / 1000000000 := by
  have h0 : grid1394a 72 = (7 / 30 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 73 = (88 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_73 : grid1394Col 73 ≤ 466841 / 125000000 := by
  have h0 : grid1394a 73 = (88 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 74 = (59 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_74 : grid1394Col 74 ≤ 924811 / 250000000 := by
  have h0 : grid1394a 74 = (59 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 75 = (89 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_75 : grid1394Col 75 ≤ 1832069 / 500000000 := by
  have h0 : grid1394a 75 = (89 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 76 = (179 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_76 : grid1394Col 76 ≤ 3629227 / 1000000000 := by
  have h0 : grid1394a 76 = (179 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 77 = (6 / 25 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_77 : grid1394Col 77 ≤ 898671 / 250000000 := by
  have h0 : grid1394a 77 = (6 / 25 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 78 = (181 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_78 : grid1394Col 78 ≤ 890081 / 250000000 := by
  have h0 : grid1394a 78 = (181 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 79 = (91 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_79 : grid1394Col 79 ≤ 44079 / 12500000 := by
  have h0 : grid1394a 79 = (91 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 80 = (61 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_80 : grid1394Col 80 ≤ 3492489 / 1000000000 := by
  have h0 : grid1394a 80 = (61 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 81 = (92 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_81 : grid1394Col 81 ≤ 691801 / 200000000 := by
  have h0 : grid1394a 81 = (92 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 82 = (37 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_82 : grid1394Col 82 ≤ 1712841 / 500000000 := by
  have h0 : grid1394a 82 = (37 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 83 = (31 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_83 : grid1394Col 83 ≤ 424087 / 125000000 := by
  have h0 : grid1394a 83 = (31 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 84 = (187 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_84 : grid1394Col 84 ≤ 1679931 / 500000000 := by
  have h0 : grid1394a 84 = (187 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 85 = (94 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_85 : grid1394Col 85 ≤ 665471 / 200000000 := by
  have h0 : grid1394a 85 = (94 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 86 = (63 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_86 : grid1394Col 86 ≤ 329499 / 100000000 := by
  have h0 : grid1394a 86 = (63 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 87 = (19 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_87 : grid1394Col 87 ≤ 3262943 / 1000000000 := by
  have h0 : grid1394a 87 = (19 / 75 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 88 = (191 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_88 : grid1394Col 88 ≤ 3231029 / 1000000000 := by
  have h0 : grid1394a 88 = (191 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 89 = (32 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_89 : grid1394Col 89 ≤ 3199423 / 1000000000 := by
  have h0 : grid1394a 89 = (32 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 90 = (193 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_90 : grid1394Col 90 ≤ 3167943 / 1000000000 := by
  have h0 : grid1394a 90 = (193 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 91 = (97 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_91 : grid1394Col 91 ≤ 3136761 / 1000000000 := by
  have h0 : grid1394a 91 = (97 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 92 = (13 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_92 : grid1394Col 92 ≤ 3105697 / 1000000000 := by
  have h0 : grid1394a 92 = (13 / 50 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 93 = (98 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_93 : grid1394Col 93 ≤ 3074923 / 1000000000 := by
  have h0 : grid1394a 93 = (98 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 94 = (197 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_94 : grid1394Col 94 ≤ 1522129 / 500000000 := by
  have h0 : grid1394a 94 = (197 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 95 = (33 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_95 : grid1394Col 95 ≤ 753469 / 250000000 := by
  have h0 : grid1394a 95 = (33 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 96 = (199 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_96 : grid1394Col 96 ≤ 1491797 / 500000000 := by
  have h0 : grid1394a 96 = (199 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 97 = (4 / 15 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_97 : grid1394Col 97 ≤ 2953587 / 1000000000 := by
  have h0 : grid1394a 97 = (4 / 15 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 98 = (67 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_98 : grid1394Col 98 ≤ 2923673 / 1000000000 := by
  have h0 : grid1394a 98 = (67 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 99 = (101 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_99 : grid1394Col 99 ≤ 723507 / 250000000 := by
  have h0 : grid1394a 99 = (101 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 100 = (203 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_100 : grid1394Col 100 ≤ 2864467 / 1000000000 := by
  have h0 : grid1394a 100 = (203 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 101 = (34 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_101 : grid1394Col 101 ≤ 2835167 / 1000000000 := by
  have h0 : grid1394a 101 = (34 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 102 = (41 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_102 : grid1394Col 102 ≤ 561189 / 200000000 := by
  have h0 : grid1394a 102 = (41 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 103 = (103 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_103 : grid1394Col 103 ≤ 2776977 / 1000000000 := by
  have h0 : grid1394a 103 = (103 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 104 = (69 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_104 : grid1394Col 104 ≤ 34351 / 12500000 := by
  have h0 : grid1394a 104 = (69 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 105 = (104 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_105 : grid1394Col 105 ≤ 271943 / 100000000 := by
  have h0 : grid1394a 105 = (104 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 106 = (209 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_106 : grid1394Col 106 ≤ 672711 / 250000000 := by
  have h0 : grid1394a 106 = (209 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 107 = (7 / 25 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_107 : grid1394Col 107 ≤ 213 / 80000 := by
  have h0 : grid1394a 107 = (7 / 25 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 108 = (211 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_108 : grid1394Col 108 ≤ 658553 / 250000000 := by
  have h0 : grid1394a 108 = (211 / 750 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 109 = (106 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_109 : grid1394Col 109 ≤ 32577 / 12500000 := by
  have h0 : grid1394a 109 = (106 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 110 = (71 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_110 : grid1394Col 110 ≤ 1289079 / 500000000 := by
  have h0 : grid1394a 110 = (71 / 250 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 111 = (107 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_111 : grid1394Col 111 ≤ 510077 / 200000000 := by
  have h0 : grid1394a 111 = (107 / 375 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 112 = (43 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_112 : grid1394Col 112 ≤ 78833 / 31250000 := by
  have h0 : grid1394a 112 = (43 / 150 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 113 = (36 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col_113 : grid1394Col 113 ≤ 233719 / 125000000 := by
  have h0 : grid1394a 113 = (36 / 125 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  have h1 : grid1394a 114 = (289 / 1000 : ℝ) := by norm_num [grid1394a, max_def, min_def]
  simp only [grid1394Col, grid1394b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_0 : grid1394Col2 0 ≤ 308517 / 500000000 := by
  have h0 : grid1394a2 0 = (289 / 1000 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 1 = (217 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_1 : grid1394Col2 1 ≤ 2455029 / 1000000000 := by
  have h0 : grid1394a2 1 = (217 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 2 = (109 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_2 : grid1394Col2 2 ≤ 297143 / 125000000 := by
  have h0 : grid1394a2 2 = (109 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 3 = (73 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_3 : grid1394Col2 3 ≤ 1149751 / 500000000 := by
  have h0 : grid1394a2 3 = (73 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 4 = (22 / 75 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_4 : grid1394Col2 4 ≤ 34723 / 15625000 := by
  have h0 : grid1394a2 4 = (22 / 75 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 5 = (221 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_5 : grid1394Col2 5 ≤ 107263 / 50000000 := by
  have h0 : grid1394a2 5 = (221 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 6 = (37 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_6 : grid1394Col2 6 ≤ 2068639 / 1000000000 := by
  have h0 : grid1394a2 6 = (37 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 7 = (223 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_7 : grid1394Col2 7 ≤ 398443 / 200000000 := by
  have h0 : grid1394a2 7 = (223 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 8 = (112 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_8 : grid1394Col2 8 ≤ 958079 / 500000000 := by
  have h0 : grid1394a2 8 = (112 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 9 = (3 / 10 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_9 : grid1394Col2 9 ≤ 1840277 / 1000000000 := by
  have h0 : grid1394a2 9 = (3 / 10 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 10 = (113 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_10 : grid1394Col2 10 ≤ 882371 / 500000000 := by
  have h0 : grid1394a2 10 = (113 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 11 = (227 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_11 : grid1394Col2 11 ≤ 21117 / 12500000 := by
  have h0 : grid1394a2 11 = (227 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 12 = (38 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_12 : grid1394Col2 12 ≤ 1614303 / 1000000000 := by
  have h0 : grid1394a2 12 = (38 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 13 = (229 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_13 : grid1394Col2 13 ≤ 769689 / 500000000 := by
  have h0 : grid1394a2 13 = (229 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 14 = (23 / 75 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_14 : grid1394Col2 14 ≤ 732379 / 500000000 := by
  have h0 : grid1394a2 14 = (23 / 75 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 15 = (77 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_15 : grid1394Col2 15 ≤ 173781 / 125000000 := by
  have h0 : grid1394a2 15 = (77 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 16 = (116 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_16 : grid1394Col2 16 ≤ 658011 / 500000000 := by
  have h0 : grid1394a2 16 = (116 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 17 = (233 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_17 : grid1394Col2 17 ≤ 248377 / 200000000 := by
  have h0 : grid1394a2 17 = (233 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 18 = (39 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_18 : grid1394Col2 18 ≤ 1168011 / 1000000000 := by
  have h0 : grid1394a2 18 = (39 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 19 = (47 / 150 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_19 : grid1394Col2 19 ≤ 547103 / 500000000 := by
  have h0 : grid1394a2 19 = (47 / 150 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 20 = (118 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_20 : grid1394Col2 20 ≤ 255161 / 250000000 := by
  have h0 : grid1394a2 20 = (118 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 21 = (79 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_21 : grid1394Col2 21 ≤ 947129 / 1000000000 := by
  have h0 : grid1394a2 21 = (79 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 22 = (119 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_22 : grid1394Col2 22 ≤ 873837 / 1000000000 := by
  have h0 : grid1394a2 22 = (119 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 23 = (239 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_23 : grid1394Col2 23 ≤ 800571 / 1000000000 := by
  have h0 : grid1394a2 23 = (239 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 24 = (8 / 25 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_24 : grid1394Col2 24 ≤ 727509 / 1000000000 := by
  have h0 : grid1394a2 24 = (8 / 25 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 25 = (241 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_25 : grid1394Col2 25 ≤ 163613 / 250000000 := by
  have h0 : grid1394a2 25 = (241 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 26 = (121 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_26 : grid1394Col2 26 ≤ 290789 / 500000000 := by
  have h0 : grid1394a2 26 = (121 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 27 = (81 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_27 : grid1394Col2 27 ≤ 508689 / 1000000000 := by
  have h0 : grid1394a2 27 = (81 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 28 = (122 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_28 : grid1394Col2 28 ≤ 217981 / 500000000 := by
  have h0 : grid1394a2 28 = (122 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 29 = (49 / 150 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_29 : grid1394Col2 29 ≤ 363199 / 1000000000 := by
  have h0 : grid1394a2 29 = (49 / 150 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 30 = (41 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_30 : grid1394Col2 30 ≤ 290579 / 1000000000 := by
  have h0 : grid1394a2 30 = (41 / 125 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 31 = (247 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_31 : grid1394Col2 31 ≤ 108951 / 500000000 := by
  have h0 : grid1394a2 31 = (247 / 750 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 32 = (124 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_32 : grid1394Col2 32 ≤ 72673 / 500000000 := by
  have h0 : grid1394a2 32 = (124 / 375 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 33 = (83 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_33 : grid1394Col2 33 ≤ 72713 / 1000000000 := by
  have h0 : grid1394a2 33 = (83 / 250 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 34 = (1 / 3 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_col2_34 : grid1394Col2 34 ≤ 1 / 1000000000 := by
  have h0 : grid1394a2 34 = (1 / 3 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  have h1 : grid1394a2 35 = (100001 / 300000 : ℝ) := by norm_num [grid1394a2, max_def, min_def]
  simp only [grid1394Col2, grid1394b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1394_blk1_0 : ∑ x ∈ range 25, grid1394Col x ≤ 32985097 / 200000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [grid1394_col_0, grid1394_col_1, grid1394_col_2, grid1394_col_3, grid1394_col_4, grid1394_col_5, grid1394_col_6, grid1394_col_7, grid1394_col_8, grid1394_col_9, grid1394_col_10, grid1394_col_11, grid1394_col_12, grid1394_col_13, grid1394_col_14, grid1394_col_15, grid1394_col_16, grid1394_col_17, grid1394_col_18, grid1394_col_19, grid1394_col_20, grid1394_col_21, grid1394_col_22, grid1394_col_23, grid1394_col_24]

theorem grid1394_blk1_1 : ∑ x ∈ range 25, grid1394Col (25 + x) ≤ 132027069 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid1394_col_25, grid1394_col_26, grid1394_col_27, grid1394_col_28, grid1394_col_29, grid1394_col_30, grid1394_col_31, grid1394_col_32, grid1394_col_33, grid1394_col_34, grid1394_col_35, grid1394_col_36, grid1394_col_37, grid1394_col_38, grid1394_col_39, grid1394_col_40, grid1394_col_41, grid1394_col_42, grid1394_col_43, grid1394_col_44, grid1394_col_45, grid1394_col_46, grid1394_col_47, grid1394_col_48, grid1394_col_49]

theorem grid1394_blk1_2 : ∑ x ∈ range 25, grid1394Col (50 + x) ≤ 4155067 / 40000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid1394_col_50, grid1394_col_51, grid1394_col_52, grid1394_col_53, grid1394_col_54, grid1394_col_55, grid1394_col_56, grid1394_col_57, grid1394_col_58, grid1394_col_59, grid1394_col_60, grid1394_col_61, grid1394_col_62, grid1394_col_63, grid1394_col_64, grid1394_col_65, grid1394_col_66, grid1394_col_67, grid1394_col_68, grid1394_col_69, grid1394_col_70, grid1394_col_71, grid1394_col_72, grid1394_col_73, grid1394_col_74]

theorem grid1394_blk1_3 : ∑ x ∈ range 25, grid1394Col (75 + x) ≤ 81718507 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid1394_col_75, grid1394_col_76, grid1394_col_77, grid1394_col_78, grid1394_col_79, grid1394_col_80, grid1394_col_81, grid1394_col_82, grid1394_col_83, grid1394_col_84, grid1394_col_85, grid1394_col_86, grid1394_col_87, grid1394_col_88, grid1394_col_89, grid1394_col_90, grid1394_col_91, grid1394_col_92, grid1394_col_93, grid1394_col_94, grid1394_col_95, grid1394_col_96, grid1394_col_97, grid1394_col_98, grid1394_col_99]

theorem grid1394_blk1_4 : ∑ x ∈ range 14, grid1394Col (100 + x) ≤ 36864733 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid1394_col_100, grid1394_col_101, grid1394_col_102, grid1394_col_103, grid1394_col_104, grid1394_col_105, grid1394_col_106, grid1394_col_107, grid1394_col_108, grid1394_col_109, grid1394_col_110, grid1394_col_111, grid1394_col_112, grid1394_col_113]

/-- **The `T₁` grid sum**: `0.5194125… ⩽ 41553 / 80000` (block sums joined with `Finset.sum_range_add`). -/
theorem gridSum1394_zero_le :
    gridSumCol grid1394a grid1394b 114 grid1394K ≤ 41553 / 80000 := by
  have h : gridSumCol grid1394a grid1394b 114 grid1394K = ∑ i ∈ range 114, grid1394Col i := rfl
  rw [h]
  have e1 : ∑ i ∈ range 50, grid1394Col i = ∑ i ∈ range 25, grid1394Col i + ∑ x ∈ range 25, grid1394Col (25 + x) :=
    Finset.sum_range_add grid1394Col 25 25
  have e2 : ∑ i ∈ range 75, grid1394Col i = ∑ i ∈ range 50, grid1394Col i + ∑ x ∈ range 25, grid1394Col (50 + x) :=
    Finset.sum_range_add grid1394Col 50 25
  have e3 : ∑ i ∈ range 100, grid1394Col i = ∑ i ∈ range 75, grid1394Col i + ∑ x ∈ range 25, grid1394Col (75 + x) :=
    Finset.sum_range_add grid1394Col 75 25
  have e4 : ∑ i ∈ range 114, grid1394Col i = ∑ i ∈ range 100, grid1394Col i + ∑ x ∈ range 14, grid1394Col (100 + x) :=
    Finset.sum_range_add grid1394Col 100 14
  linarith [grid1394_blk1_0, grid1394_blk1_1, grid1394_blk1_2, grid1394_blk1_3, grid1394_blk1_4, e1, e2, e3, e4]

theorem grid1394_blk2_0 : ∑ x ∈ range 25, grid1394Col2 x ≤ 38586133 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [grid1394_col2_0, grid1394_col2_1, grid1394_col2_2, grid1394_col2_3, grid1394_col2_4, grid1394_col2_5, grid1394_col2_6, grid1394_col2_7, grid1394_col2_8, grid1394_col2_9, grid1394_col2_10, grid1394_col2_11, grid1394_col2_12, grid1394_col2_13, grid1394_col2_14, grid1394_col2_15, grid1394_col2_16, grid1394_col2_17, grid1394_col2_18, grid1394_col2_19, grid1394_col2_20, grid1394_col2_21, grid1394_col2_22, grid1394_col2_23, grid1394_col2_24]

theorem grid1394_blk2_1 : ∑ x ∈ range 10, grid1394Col2 (25 + x) ≤ 3270421 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid1394_col2_25, grid1394_col2_26, grid1394_col2_27, grid1394_col2_28, grid1394_col2_29, grid1394_col2_30, grid1394_col2_31, grid1394_col2_32, grid1394_col2_33, grid1394_col2_34]

/-- **The `T₂` grid sum**: `0.0418566… ⩽ 209283 / 5000000` (block sums joined with `Finset.sum_range_add`). -/
theorem gridSum1394_one_le :
    gridSumCol grid1394a2 grid1394b2 35 grid1394K2 ≤ 209283 / 5000000 := by
  have h : gridSumCol grid1394a2 grid1394b2 35 grid1394K2 = ∑ i ∈ range 35, grid1394Col2 i := rfl
  rw [h]
  have e1 : ∑ i ∈ range 35, grid1394Col2 i = ∑ i ∈ range 25, grid1394Col2 i + ∑ x ∈ range 10, grid1394Col2 (25 + x) :=
    Finset.sum_range_add grid1394Col2 25 10
  linarith [grid1394_blk2_0, grid1394_blk2_1, e1]

/-! ### The covers -/

/-- **The `T₁` cover** at `(13 / 94, 289 / 1000)`: eventually every triple of `T₁` has `p₁` in a
column `i < 114` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover1394_zero : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (13 / 94) (289 / 1000) 0 x,
    ∃ i ∈ range 114, ∃ k ∈ range (grid1394K i),
      t.1 ∈ piece grid1394a x i ∧ t.2.1 ∈ piece (grid1394b i) x k := by
  filter_upwards [ChenCover5.eventually_four_mul_add_three_lt_tc5, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hz1, hy1, hy2, hN, -⟩ := mem_switchedTriplesGen_zero.mp htm
  rw [le_zGen_iff] at hz1
  rw [lt_yGen_iff] at hy1
  rw [le_yGen_iff] at hy2
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid1394a hp1 114
    (by rw [grid1394a_zero]; exact hz1) (by rw [grid1394a_last]; exact hy1)
  have hiN := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid1394b i) hp2 (grid1394K i)
    (by rw [grid1394b_zero i]; exact hy2)
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := ChenCover5.four_mul_add_three_lt_of_tc5 hx1 h4 hai hcon (grid1394_cap hiN)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover** at `(13 / 94, 289 / 1000)`: eventually every triple of `T₂` has `p₁` in a
column `i < 35` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover1394_one : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (13 / 94) (289 / 1000) 1 x,
    ∃ i ∈ range 35, ∃ k ∈ range (grid1394K2 i),
      t.1 ∈ piece grid1394a2 x i ∧ t.2.1 ∈ piece (grid1394b2 i) x k := by
  filter_upwards [ChenCover5.eventually_four_mul_add_three_lt_tc5, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid1394a2 hp1 35
    (by rw [grid1394a2_zero]; exact hy1)
    (by
      by_contra hcon
      rw [not_lt, grid1394a2_last] at hcon
      have := ChenCover5.four_mul_add_three_lt_of_tc5 hx1 h4 hcon (hcon.trans h12') (by norm_num)
      linarith)
  have hiN := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid1394b2 i) hp2 (grid1394K2 i)
    (by rw [grid1394b2_zero hiN]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := ChenCover5.four_mul_add_three_lt_of_tc5 hx1 h4 hai hcon (grid1394_cap2 hiN)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bounds -/

/-- The grid densities at `(13 / 94, 289 / 1000)`: `D₀ = 41553 / 80000` for `T₁` and `D₁ = 209283 / 5000000` for `T₂`. -/
noncomputable def switchedDensity1394 (j : Fin 2) : ℝ :=
  if j = 0 then 41553 / 80000 else 209283 / 5000000

theorem switchedDensity1394_nonneg (j : Fin 2) : 0 ≤ switchedDensity1394 j := by
  unfold switchedDensity1394; split_ifs <;> norm_num

/-- **The `T₁` mass at `(13 / 94, 289 / 1000)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₀ ⩽ (D₀ + η)·2x/log x`. -/
theorem switchedMass1394_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 94) (289 / 1000) 0 x : ℝ) ≤
      (switchedDensity1394 0 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (13 / 94) (289 / 1000) 0 grid1394a grid1394b 114 grid1394K
    (fun i _ => ⟨grid1394a_pos i, grid1394a_mono i⟩)
    (fun i _ k _ => ⟨grid1394b_pos i k, grid1394b_mono i k⟩)
    grid1394_hab cover1394_zero hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity1394 0 = 41553 / 80000 := by simp [switchedDensity1394]
  rw [e]
  linarith [gridSum1394_zero_le]

/-- **The `T₂` mass at `(13 / 94, 289 / 1000)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₁ ⩽ (D₁ + η)·2x/log x`. -/
theorem switchedMass1394_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 94) (289 / 1000) 1 x : ℝ) ≤
      (switchedDensity1394 1 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (13 / 94) (289 / 1000) 1 grid1394a2 grid1394b2 35
    grid1394K2 (fun i _ => ⟨grid1394a2_pos i, grid1394a2_mono i⟩)
    (fun i _ k _ => ⟨grid1394b2_pos i k, grid1394b2_mono i k⟩)
    grid1394_hab2 cover1394_one hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity1394 1 = 209283 / 5000000 := by simp [switchedDensity1394]
  rw [e]
  linarith [gridSum1394_one_le]

theorem switchedMass1394_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 94) (289 / 1000) j x : ℝ) ≤
      (switchedDensity1394 j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass1394_le_zero hSW hη
  · exact switchedMass1394_le_one hSW hη

/-- `switchedMass1394_le` with `siegelWalfisz_proved`. Unconditional. -/
theorem switchedMass1394_le_proved (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 94) (289 / 1000) j x : ℝ) ≤
      (switchedDensity1394 j + η) * (2 * x / Real.log x) :=
  switchedMass1394_le siegelWalfisz_proved j hη

/-! ### The margin with the grid densities -/

/-- **The margin with grid densities at `(13 / 94, 289 / 1000)`**: the bracket exceeds twice the
switched part with `D₀`, `D₁` in place of `δ₁`, `δ₂` by at least `1 / 100` (doubled units).
Unconditional; a constant comparison, not a count. -/
theorem chenMarginD1394_ge :
    1 / 100 + 2 * (6 * (13 / 94) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * switchedDensity1394 0 + switchedDensity1394 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (13 / 94)) -
        (∫ t in (13 / 94 : ℝ)..(289 / 1000),
          ChenMargin.sieveF0 ((499 / 1000 - t) / (13 / 94)) / t) := by
  have e0 : switchedDensity1394 0 = 41553 / 80000 := by simp [switchedDensity1394]
  have e1 : switchedDensity1394 1 = 209283 / 5000000 := by simp [switchedDensity1394]
  have hF : ChenMargin.sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact ChenMargin.sieveF0_of_le (by norm_num)
  rw [ChenMargin1394.cm1394_S2_eq, ChenMargin1394.cm1394_arg, hF, e0, e1]
  have h1 := ChenMargin1394.cm1394_sieveSmallF0_ge
  have h2 := ChenMargin1394.cm1394_log_S2_le
  have h2' : Real.log (1633139 / 455000) / (23453 / 6500) ≤ ((127796179 / 100000000 : ℝ) : ℝ) / (23453 / 6500) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.SwitchedGrid1394
