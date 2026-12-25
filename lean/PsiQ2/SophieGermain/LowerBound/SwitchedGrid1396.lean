import PsiQ2.SophieGermain.LowerBound.ChenMargin1396

/-!
# Brief 102, WS2: the density grids at `(α, β) = (13/96, 29/100)`, resolution `1/400`

**Conditional file** for the density bounds (`siegelWalfisz_obligation`, through
`SwitchedMassGen.switchedWGen_le_gridCol`); their `_proved` forms, the grid tables and the
margin are unconditional. The cover threshold is `2001/2000` (`ChenNumericsGen`), and every
column's last row ends exactly at `(2001/2000 − aᵢ)/2`, written with `min`, so that one
generic argument covers every cell:

* **`T₁` (`j = 0`)**: columns `aᵢ = max(13/96, (54 + i)/400)`, `i < 62`, covering
  `p₁ ∈ [x^{13/96}, x^{29/100})`; rows `min((116 + k)/400, (2001/2000 − aᵢ)/2)`, `k ⩽ Kᵢ`,
  `Kᵢ = (116 − i)/2`. Grid sum `0.53951448…`, bounded by `D₀ = 2697573/5000000`.
* **`T₂` (`j = 1`)**: columns `aᵢ = min((116 + i)/400, 2001/6000)`, `i < 18`, covering
  `p₁ ∈ [x^{29/100}, x^{2001/6000})`; rows `min((116 + i + k)/400, (2001/2000 − aᵢ)/2)`,
  starting at the column's own `aᵢ`, `Kᵢ = (54 − 3i)/2`. Grid sum `0.04159843…`, bounded by
  `D₁ = 83197/2000000`.

The column sums are certified as rationals by `norm_num`, one lemma per column; the values
were generated exactly beforehand (`tools/chen_exponent/frontier.py` for the scheme, Brief
101's per-column rows without snapping). Every box has `a + b ⩽ 7/10`.

`chenMarginD1396_ge`: the bracket at `(13/96, 29/100)` exceeds twice the switched part
computed with `D₀`, `D₁` by at least `1/100` (doubled units; `1/200` in margin units), the
full budget. A constant comparison, not a count.
-/

namespace PsiQ2.SwitchedGrid1396

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen
  PsiQ2.ChenNumericsGen

/-! ### The `T₁` grid -/

/-- Columns `aᵢ = max(13/96, (54 + i)/400)`: `a₀ = 13/96`, then multiples of `1/400`. -/
noncomputable def grid1396a (i : ℕ) : ℝ := max (13 / 96) ((54 + (i : ℝ)) / 400)

/-- Rows of column `i`: `min((116 + k)/400, (2001/2000 − aᵢ)/2)`. -/
noncomputable def grid1396b (i k : ℕ) : ℝ :=
  min ((116 + (k : ℝ)) / 400) ((2001 / 2000 - grid1396a i) / 2)

/-- Column `i` of the `T₁` grid has `(116 − i)/2` rows. -/
def grid1396K (i : ℕ) : ℕ := (116 - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def grid1396Col (i : ℕ) : ℝ := ∑ k ∈ range ((116 - i) / 2),
    (grid1396a (i + 1) / grid1396a i - 1) * (grid1396b i (k + 1) / grid1396b i k - 1) /
      (1 - grid1396a (i + 1) - grid1396b i (k + 1))

theorem grid1396a_zero : grid1396a 0 = 13 / 96 := by norm_num [grid1396a, max_def]

theorem grid1396a_last : grid1396a 62 = 29 / 100 := by norm_num [grid1396a, max_def]

theorem grid1396a_ge (i : ℕ) : (54 + (i : ℝ)) / 400 ≤ grid1396a i := le_max_right _ _

theorem grid1396a_le {i : ℕ} (hi : i < 62) : grid1396a i ≤ 29 / 100 := by
  have : (i : ℝ) ≤ 61 := by exact_mod_cast (by omega : i ≤ 61)
  exact max_le (by norm_num) (by linarith)

theorem grid1396a_pos (i : ℕ) : 0 < grid1396a i := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem grid1396a_mono (i : ℕ) : grid1396a i ≤ grid1396a (i + 1) := by
  unfold grid1396a; push_cast; exact max_le_max le_rfl (by linarith)

theorem grid1396a_succ_le (i : ℕ) : grid1396a (i + 1) ≤ grid1396a i + 1 / 400 := by
  unfold grid1396a; push_cast
  exact max_le (by linarith [le_max_left (13 / 96 : ℝ) ((54 + (i : ℝ)) / 400)])
    (by linarith [le_max_right (13 / 96 : ℝ) ((54 + (i : ℝ)) / 400)])

theorem grid1396b_le_cap (i k : ℕ) : grid1396b i k ≤ (2001 / 2000 - grid1396a i) / 2 :=
  min_le_right _ _

theorem grid1396b_pos {i : ℕ} (hi : i < 62) (k : ℕ) : 0 < grid1396b i k :=
  lt_min (by positivity) (by linarith [grid1396a_le hi])

theorem grid1396b_mono (i k : ℕ) : grid1396b i k ≤ grid1396b i (k + 1) := by
  unfold grid1396b; push_cast; exact min_le_min (by linarith) le_rfl

theorem grid1396b_zero {i : ℕ} (hi : i < 62) : grid1396b i 0 = 29 / 100 := by
  unfold grid1396b
  rw [min_eq_left (by push_cast; linarith [grid1396a_le hi])]
  norm_num

/-- The last row of column `i` reaches the cover bound: `2001/2000 ⩽ aᵢ + 2·b_{i,Kᵢ}`. -/
theorem grid1396_cap {i : ℕ} (hi : i < 62) :
    2001 / 2000 ≤ grid1396a i + 2 * grid1396b i (grid1396K i) := by
  have hK : (115 : ℝ) ≤ 2 * (grid1396K i : ℝ) + i := by
    have : 115 ≤ 2 * grid1396K i + i := by unfold grid1396K; omega
    exact_mod_cast this
  have ha := grid1396a_ge i
  unfold grid1396b
  rcases min_cases ((116 + (grid1396K i : ℝ)) / 400) ((2001 / 2000 - grid1396a i) / 2) with
    ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem grid1396_hab : ∀ i ∈ range 62, ∀ k ∈ range (grid1396K i),
    grid1396a (i + 1) + grid1396b i (k + 1) ≤ 7 / 10 := by
  intro i hi k _
  have hi' := Finset.mem_range.mp hi
  linarith [grid1396a_succ_le i, grid1396b_le_cap i (k + 1), grid1396a_le hi']

/-! ### The `T₂` grid, rows per column -/

/-- Columns `aᵢ = min((116 + i)/400, 2001/6000)`. -/
noncomputable def grid1396a2 (i : ℕ) : ℝ := min ((116 + (i : ℝ)) / 400) (2001 / 6000)

/-- Rows of column `i`: `min((116 + i + k)/400, (2001/2000 − aᵢ)/2)`, from the column's own
`aᵢ`. -/
noncomputable def grid1396b2 (i k : ℕ) : ℝ :=
  min ((116 + (i : ℝ) + (k : ℝ)) / 400) ((2001 / 2000 - grid1396a2 i) / 2)

/-- Column `i` of the `T₂` grid has `(54 − 3i)/2` rows. -/
def grid1396K2 (i : ℕ) : ℕ := (54 - 3 * i) / 2

/-- The column sums of the `T₂` grid. -/
noncomputable def grid1396Col2 (i : ℕ) : ℝ := ∑ k ∈ range ((54 - 3 * i) / 2),
    (grid1396a2 (i + 1) / grid1396a2 i - 1) * (grid1396b2 i (k + 1) / grid1396b2 i k - 1) /
      (1 - grid1396a2 (i + 1) - grid1396b2 i (k + 1))

theorem grid1396a2_zero : grid1396a2 0 = 29 / 100 := by norm_num [grid1396a2, min_def]

theorem grid1396a2_last : grid1396a2 18 = 2001 / 6000 := by norm_num [grid1396a2, min_def]

theorem grid1396a2_le (i : ℕ) : grid1396a2 i ≤ 2001 / 6000 := min_le_right _ _

theorem grid1396a2_eq {i : ℕ} (hi : i < 18) : grid1396a2 i = (116 + (i : ℝ)) / 400 := by
  have : (i : ℝ) ≤ 17 := by exact_mod_cast (by omega : i ≤ 17)
  unfold grid1396a2; exact min_eq_left (by linarith)

theorem grid1396a2_pos (i : ℕ) : 0 < grid1396a2 i := lt_min (by positivity) (by norm_num)

theorem grid1396a2_mono (i : ℕ) : grid1396a2 i ≤ grid1396a2 (i + 1) := by
  unfold grid1396a2; push_cast; exact min_le_min (by linarith) le_rfl

theorem grid1396a2_succ_le (i : ℕ) : grid1396a2 (i + 1) ≤ grid1396a2 i + 1 / 400 := by
  unfold grid1396a2; push_cast
  rcases min_cases ((116 + (i : ℝ)) / 400) (2001 / 6000 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem grid1396b2_le_cap (i k : ℕ) : grid1396b2 i k ≤ (2001 / 2000 - grid1396a2 i) / 2 :=
  min_le_right _ _

theorem grid1396b2_pos (i k : ℕ) : 0 < grid1396b2 i k :=
  lt_min (by positivity) (by linarith [grid1396a2_le i])

theorem grid1396b2_mono (i k : ℕ) : grid1396b2 i k ≤ grid1396b2 i (k + 1) := by
  unfold grid1396b2; push_cast; exact min_le_min (by linarith) le_rfl

theorem grid1396b2_zero {i : ℕ} (hi : i < 18) : grid1396b2 i 0 = grid1396a2 i := by
  have : (i : ℝ) ≤ 17 := by exact_mod_cast (by omega : i ≤ 17)
  unfold grid1396b2
  rw [grid1396a2_eq hi, Nat.cast_zero, add_zero]
  exact min_eq_left (by linarith)

/-- The last row of `T₂` column `i` reaches the cover bound. -/
theorem grid1396_cap2 {i : ℕ} (hi : i < 18) :
    2001 / 2000 ≤ grid1396a2 i + 2 * grid1396b2 i (grid1396K2 i) := by
  have hK : (53 : ℝ) ≤ 2 * (grid1396K2 i : ℝ) + 3 * i := by
    have : 53 ≤ 2 * grid1396K2 i + 3 * i := by unfold grid1396K2; omega
    exact_mod_cast this
  have ha := grid1396a2_eq hi
  unfold grid1396b2
  rcases min_cases ((116 + (i : ℝ) + (grid1396K2 i : ℝ)) / 400)
      ((2001 / 2000 - grid1396a2 i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem grid1396_hab2 : ∀ i ∈ range 18, ∀ k ∈ range (grid1396K2 i),
    grid1396a2 (i + 1) + grid1396b2 i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [grid1396a2_succ_le i, grid1396b2_le_cap i (k + 1), grid1396a2_le i]

/-! ### The column sums -/

theorem grid1396_col_0 : grid1396Col 0 ≤ 12312523 / 1000000000 := by
  have h0 : grid1396a 0 = (13 / 96 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 1 = (11 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_1 : grid1396Col 1 ≤ 2904249 / 200000000 := by
  have h0 : grid1396a 1 = (11 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 2 = (7 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_2 : grid1396Col 2 ≤ 14212271 / 1000000000 := by
  have h0 : grid1396a 2 = (7 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 3 = (57 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_3 : grid1396Col 3 ≤ 1739129 / 125000000 := by
  have h0 : grid1396a 3 = (57 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 4 = (29 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_4 : grid1396Col 4 ≤ 2724769 / 200000000 := by
  have h0 : grid1396a 4 = (29 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 5 = (59 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_5 : grid1396Col 5 ≤ 2668673 / 200000000 := by
  have h0 : grid1396a 5 = (59 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 6 = (3 / 20 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_6 : grid1396Col 6 ≤ 2614393 / 200000000 := by
  have h0 : grid1396a 6 = (3 / 20 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 7 = (61 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_7 : grid1396Col 7 ≤ 12808379 / 1000000000 := by
  have h0 : grid1396a 7 = (61 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 8 = (31 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_8 : grid1396Col 8 ≤ 12553023 / 1000000000 := by
  have h0 : grid1396a 8 = (31 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 9 = (63 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_9 : grid1396Col 9 ≤ 12304697 / 1000000000 := by
  have h0 : grid1396a 9 = (63 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 10 = (4 / 25 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_10 : grid1396Col 10 ≤ 753991 / 62500000 := by
  have h0 : grid1396a 10 = (4 / 25 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 11 = (13 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_11 : grid1396Col 11 ≤ 2957339 / 250000000 := by
  have h0 : grid1396a 11 = (13 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 12 = (33 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_12 : grid1396Col 12 ≤ 2900421 / 250000000 := by
  have h0 : grid1396a 12 = (33 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 13 = (67 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_13 : grid1396Col 13 ≤ 355617 / 31250000 := by
  have h0 : grid1396a 13 = (67 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 14 = (17 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_14 : grid1396Col 14 ≤ 11164049 / 1000000000 := by
  have h0 : grid1396a 14 = (17 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 15 = (69 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_15 : grid1396Col 15 ≤ 10953549 / 1000000000 := by
  have h0 : grid1396a 15 = (69 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 16 = (7 / 40 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_16 : grid1396Col 16 ≤ 429951 / 40000000 := by
  have h0 : grid1396a 16 = (7 / 40 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 17 = (71 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_17 : grid1396Col 17 ≤ 2637179 / 250000000 := by
  have h0 : grid1396a 17 = (71 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 18 = (9 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_18 : grid1396Col 18 ≤ 10353923 / 1000000000 := by
  have h0 : grid1396a 18 = (9 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 19 = (73 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_19 : grid1396Col 19 ≤ 2032683 / 200000000 := by
  have h0 : grid1396a 19 = (73 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 20 = (37 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_20 : grid1396Col 20 ≤ 9977761 / 1000000000 := by
  have h0 : grid1396a 20 = (37 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 21 = (3 / 16 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_21 : grid1396Col 21 ≤ 9796007 / 1000000000 := by
  have h0 : grid1396a 21 = (3 / 16 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 22 = (19 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_22 : grid1396Col 22 ≤ 601171 / 62500000 := by
  have h0 : grid1396a 22 = (19 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 23 = (77 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_23 : grid1396Col 23 ≤ 9445021 / 1000000000 := by
  have h0 : grid1396a 23 = (77 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 24 = (39 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_24 : grid1396Col 24 ≤ 1855091 / 200000000 := by
  have h0 : grid1396a 24 = (39 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 25 = (79 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_25 : grid1396Col 25 ≤ 2277283 / 250000000 := by
  have h0 : grid1396a 25 = (79 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 26 = (1 / 5 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_26 : grid1396Col 26 ≤ 8946657 / 1000000000 := by
  have h0 : grid1396a 26 = (1 / 5 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 27 = (81 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_27 : grid1396Col 27 ≤ 1098393 / 125000000 := by
  have h0 : grid1396a 27 = (81 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 28 = (41 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_28 : grid1396Col 28 ≤ 1726241 / 200000000 := by
  have h0 : grid1396a 28 = (41 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 29 = (83 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_29 : grid1396Col 29 ≤ 2119493 / 250000000 := by
  have h0 : grid1396a 29 = (83 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 30 = (21 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_30 : grid1396Col 30 ≤ 1665613 / 200000000 := by
  have h0 : grid1396a 30 = (21 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 31 = (17 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_31 : grid1396Col 31 ≤ 8180631 / 1000000000 := by
  have h0 : grid1396a 31 = (17 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 32 = (43 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_32 : grid1396Col 32 ≤ 4018149 / 500000000 := by
  have h0 : grid1396a 32 = (43 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 33 = (87 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_33 : grid1396Col 33 ≤ 315769 / 40000000 := by
  have h0 : grid1396a 33 = (87 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 34 = (11 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_34 : grid1396Col 34 ≤ 3877523 / 500000000 := by
  have h0 : grid1396a 34 = (11 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 35 = (89 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_35 : grid1396Col 35 ≤ 7617933 / 1000000000 := by
  have h0 : grid1396a 35 = (89 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 36 = (9 / 40 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_36 : grid1396Col 36 ≤ 3741763 / 500000000 := by
  have h0 : grid1396a 36 = (9 / 40 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 37 = (91 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_37 : grid1396Col 37 ≤ 3675503 / 500000000 := by
  have h0 : grid1396a 37 = (91 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 38 = (23 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_38 : grid1396Col 38 ≤ 3610509 / 500000000 := by
  have h0 : grid1396a 38 = (23 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 39 = (93 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_39 : grid1396Col 39 ≤ 7092753 / 1000000000 := by
  have h0 : grid1396a 39 = (93 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 40 = (47 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_40 : grid1396Col 40 ≤ 6966861 / 1000000000 := by
  have h0 : grid1396a 40 = (47 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 41 = (19 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_41 : grid1396Col 41 ≤ 6842541 / 1000000000 := by
  have h0 : grid1396a 41 = (19 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 42 = (6 / 25 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_42 : grid1396Col 42 ≤ 6720447 / 1000000000 := by
  have h0 : grid1396a 42 = (6 / 25 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 43 = (97 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_43 : grid1396Col 43 ≤ 1319957 / 200000000 := by
  have h0 : grid1396a 43 = (97 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 44 = (49 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_44 : grid1396Col 44 ≤ 6481213 / 1000000000 := by
  have h0 : grid1396a 44 = (49 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 45 = (99 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_45 : grid1396Col 45 ≤ 3181971 / 500000000 := by
  have h0 : grid1396a 45 = (99 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 46 = (1 / 4 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_46 : grid1396Col 46 ≤ 6248637 / 1000000000 := by
  have h0 : grid1396a 46 = (1 / 4 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 47 = (101 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_47 : grid1396Col 47 ≤ 383407 / 62500000 := by
  have h0 : grid1396a 47 = (101 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 48 = (51 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_48 : grid1396Col 48 ≤ 1505559 / 250000000 := by
  have h0 : grid1396a 48 = (51 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 49 = (103 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_49 : grid1396Col 49 ≤ 1477757 / 250000000 := by
  have h0 : grid1396a 49 = (103 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 50 = (13 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_50 : grid1396Col 50 ≤ 5801561 / 1000000000 := by
  have h0 : grid1396a 50 = (13 / 50 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 51 = (21 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_51 : grid1396Col 51 ≤ 44477 / 7812500 := by
  have h0 : grid1396a 51 = (21 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 52 = (53 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_52 : grid1396Col 52 ≤ 558619 / 100000000 := by
  have h0 : grid1396a 52 = (53 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 53 = (107 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_53 : grid1396Col 53 ≤ 5480189 / 1000000000 := by
  have h0 : grid1396a 53 = (107 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 54 = (27 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_54 : grid1396Col 54 ≤ 5375733 / 1000000000 := by
  have h0 : grid1396a 54 = (27 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 55 = (109 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_55 : grid1396Col 55 ≤ 329503 / 62500000 := by
  have h0 : grid1396a 55 = (109 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 56 = (11 / 40 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_56 : grid1396Col 56 ≤ 258491 / 50000000 := by
  have h0 : grid1396a 56 = (11 / 40 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 57 = (111 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_57 : grid1396Col 57 ≤ 5068277 / 1000000000 := by
  have h0 : grid1396a 57 = (111 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 58 = (7 / 25 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_58 : grid1396Col 58 ≤ 4968107 / 1000000000 := by
  have h0 : grid1396a 58 = (7 / 25 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 59 = (113 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_59 : grid1396Col 59 ≤ 4868539 / 1000000000 := by
  have h0 : grid1396a 59 = (113 / 400 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 60 = (57 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_60 : grid1396Col 60 ≤ 4770267 / 1000000000 := by
  have h0 : grid1396a 60 = (57 / 200 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 61 = (23 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col_61 : grid1396Col 61 ≤ 116813 / 25000000 := by
  have h0 : grid1396a 61 = (23 / 80 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  have h1 : grid1396a 62 = (29 / 100 : ℝ) := by norm_num [grid1396a, max_def, min_def]
  simp only [grid1396Col, grid1396b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_0 : grid1396Col2 0 ≤ 915199 / 200000000 := by
  have h0 : grid1396a2 0 = (29 / 100 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 1 = (117 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_1 : grid1396Col2 1 ≤ 4301299 / 1000000000 := by
  have h0 : grid1396a2 1 = (117 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 2 = (59 / 200 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_2 : grid1396Col2 2 ≤ 4029063 / 1000000000 := by
  have h0 : grid1396a2 2 = (59 / 200 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 3 = (119 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_3 : grid1396Col2 3 ≤ 469801 / 125000000 := by
  have h0 : grid1396a2 3 = (119 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 4 = (3 / 10 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_4 : grid1396Col2 4 ≤ 1744969 / 500000000 := by
  have h0 : grid1396a2 4 = (3 / 10 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 5 = (121 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_5 : grid1396Col2 5 ≤ 402847 / 125000000 := by
  have h0 : grid1396a2 5 = (121 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 6 = (61 / 200 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_6 : grid1396Col2 6 ≤ 739383 / 250000000 := by
  have h0 : grid1396a2 6 = (61 / 200 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 7 = (123 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_7 : grid1396Col2 7 ≤ 2693329 / 1000000000 := by
  have h0 : grid1396a2 7 = (123 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 8 = (31 / 100 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_8 : grid1396Col2 8 ≤ 2430783 / 1000000000 := by
  have h0 : grid1396a2 8 = (31 / 100 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 9 = (5 / 16 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_9 : grid1396Col2 9 ≤ 1084507 / 500000000 := by
  have h0 : grid1396a2 9 = (5 / 16 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 10 = (63 / 200 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_10 : grid1396Col2 10 ≤ 1908647 / 1000000000 := by
  have h0 : grid1396a2 10 = (63 / 200 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 11 = (127 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_11 : grid1396Col2 11 ≤ 824399 / 500000000 := by
  have h0 : grid1396a2 11 = (127 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 12 = (8 / 25 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_12 : grid1396Col2 12 ≤ 86881 / 62500000 := by
  have h0 : grid1396a2 12 = (8 / 25 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 13 = (129 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_13 : grid1396Col2 13 ≤ 1131653 / 1000000000 := by
  have h0 : grid1396a2 13 = (129 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 14 = (13 / 40 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_14 : grid1396Col2 14 ≤ 109263 / 125000000 := by
  have h0 : grid1396a2 14 = (13 / 40 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 15 = (131 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_15 : grid1396Col2 15 ≤ 154139 / 250000000 := by
  have h0 : grid1396a2 15 = (131 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 16 = (33 / 100 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_16 : grid1396Col2 16 ≤ 179823 / 500000000 := by
  have h0 : grid1396a2 16 = (33 / 100 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 17 = (133 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid1396_col2_17 : grid1396Col2 17 ≤ 20403 / 500000000 := by
  have h0 : grid1396a2 17 = (133 / 400 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  have h1 : grid1396a2 18 = (667 / 2000 : ℝ) := by norm_num [grid1396a2, max_def, min_def]
  simp only [grid1396Col2, grid1396b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

/-- **The `T₁` grid sum**: `0.53951448… ⩽ D₀ = 2697573/5000000`. -/
theorem gridSum1396_zero_le :
    gridSumCol grid1396a grid1396b 62 grid1396K ≤ 2697573 / 5000000 := by
  have h : gridSumCol grid1396a grid1396b 62 grid1396K = ∑ i ∈ range 62, grid1396Col i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [grid1396_col_0, grid1396_col_1, grid1396_col_2, grid1396_col_3, grid1396_col_4,
    grid1396_col_5, grid1396_col_6, grid1396_col_7, grid1396_col_8, grid1396_col_9, grid1396_col_10,
    grid1396_col_11, grid1396_col_12, grid1396_col_13, grid1396_col_14, grid1396_col_15,
    grid1396_col_16, grid1396_col_17, grid1396_col_18, grid1396_col_19, grid1396_col_20,
    grid1396_col_21, grid1396_col_22, grid1396_col_23, grid1396_col_24, grid1396_col_25,
    grid1396_col_26, grid1396_col_27, grid1396_col_28, grid1396_col_29, grid1396_col_30,
    grid1396_col_31, grid1396_col_32, grid1396_col_33, grid1396_col_34, grid1396_col_35,
    grid1396_col_36, grid1396_col_37, grid1396_col_38, grid1396_col_39, grid1396_col_40,
    grid1396_col_41, grid1396_col_42, grid1396_col_43, grid1396_col_44, grid1396_col_45,
    grid1396_col_46, grid1396_col_47, grid1396_col_48, grid1396_col_49, grid1396_col_50,
    grid1396_col_51, grid1396_col_52, grid1396_col_53, grid1396_col_54, grid1396_col_55,
    grid1396_col_56, grid1396_col_57, grid1396_col_58, grid1396_col_59, grid1396_col_60,
    grid1396_col_61]

/-- **The `T₂` grid sum**: `0.04159843… ⩽ D₁ = 83197/2000000`. -/
theorem gridSum1396_one_le :
    gridSumCol grid1396a2 grid1396b2 18 grid1396K2 ≤ 83197 / 2000000 := by
  have h : gridSumCol grid1396a2 grid1396b2 18 grid1396K2 = ∑ i ∈ range 18, grid1396Col2 i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [grid1396_col2_0, grid1396_col2_1, grid1396_col2_2, grid1396_col2_3, grid1396_col2_4,
    grid1396_col2_5, grid1396_col2_6, grid1396_col2_7, grid1396_col2_8, grid1396_col2_9,
    grid1396_col2_10, grid1396_col2_11, grid1396_col2_12, grid1396_col2_13, grid1396_col2_14,
    grid1396_col2_15, grid1396_col2_16, grid1396_col2_17]

/-! ### The covers -/

/-- **The `T₁` cover** at `(13/96, 29/100)`: eventually every triple of `T₁` has `p₁` in a
column `i < 62` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover1396_zero : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (13 / 96) (29 / 100) 0 x,
    ∃ i ∈ range 62, ∃ k ∈ range (grid1396K i),
      t.1 ∈ piece grid1396a x i ∧ t.2.1 ∈ piece (grid1396b i) x k := by
  filter_upwards [eventually_four_mul_add_three_lt_tc, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hz1, hy1, hy2, hN, -⟩ := mem_switchedTriplesGen_zero.mp htm
  rw [le_zGen_iff] at hz1
  rw [lt_yGen_iff] at hy1
  rw [le_yGen_iff] at hy2
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid1396a hp1 62
    (by rw [grid1396a_zero]; exact hz1) (by rw [grid1396a_last]; exact hy1)
  have hi62 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid1396b i) hp2 (grid1396K i)
    (by rw [grid1396b_zero hi62]; exact hy2)
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := four_mul_add_three_lt_of_tc hx1 h4 hai hcon (grid1396_cap hi62)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover** at `(13/96, 29/100)`: eventually every triple of `T₂` has `p₁` in a
column `i < 18` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover1396_one : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (13 / 96) (29 / 100) 1 x,
    ∃ i ∈ range 18, ∃ k ∈ range (grid1396K2 i),
      t.1 ∈ piece grid1396a2 x i ∧ t.2.1 ∈ piece (grid1396b2 i) x k := by
  filter_upwards [eventually_four_mul_add_three_lt_tc, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid1396a2 hp1 18
    (by rw [grid1396a2_zero]; exact hy1)
    (by
      by_contra hcon
      rw [not_lt, grid1396a2_last] at hcon
      have := four_mul_add_three_lt_of_tc hx1 h4 hcon (hcon.trans h12') (by norm_num)
      linarith)
  have hi18 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid1396b2 i) hp2 (grid1396K2 i)
    (by rw [grid1396b2_zero hi18]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := four_mul_add_three_lt_of_tc hx1 h4 hai hcon (grid1396_cap2 hi18)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bounds -/

/-- The grid densities at `(13/96, 29/100)`: `D₀ = 2697573/5000000` for `T₁` and
`D₁ = 83197/2000000` for `T₂`. -/
noncomputable def switchedDensity1396 (j : Fin 2) : ℝ :=
  if j = 0 then 2697573 / 5000000 else 83197 / 2000000

theorem switchedDensity1396_nonneg (j : Fin 2) : 0 ≤ switchedDensity1396 j := by
  unfold switchedDensity1396; split_ifs <;> norm_num

/-- **The `T₁` mass at `(13/96, 29/100)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₀ ⩽ (D₀ + η)·2x/log x`. -/
theorem switchedMass1396_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 96) (29 / 100) 0 x : ℝ) ≤
      (switchedDensity1396 0 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (13 / 96) (29 / 100) 0 grid1396a grid1396b 62 grid1396K
    (fun i _ => ⟨grid1396a_pos i, grid1396a_mono i⟩)
    (fun i hi k _ => ⟨grid1396b_pos (Finset.mem_range.mp hi) k, grid1396b_mono i k⟩)
    grid1396_hab cover1396_zero hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity1396 0 = 2697573 / 5000000 := by simp [switchedDensity1396]
  rw [e]
  linarith [gridSum1396_zero_le]

/-- **The `T₂` mass at `(13/96, 29/100)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₁ ⩽ (D₁ + η)·2x/log x`. -/
theorem switchedMass1396_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 96) (29 / 100) 1 x : ℝ) ≤
      (switchedDensity1396 1 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (13 / 96) (29 / 100) 1 grid1396a2 grid1396b2 18
    grid1396K2 (fun i _ => ⟨grid1396a2_pos i, grid1396a2_mono i⟩)
    (fun i _ k _ => ⟨grid1396b2_pos i k, grid1396b2_mono i k⟩)
    grid1396_hab2 cover1396_one hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity1396 1 = 83197 / 2000000 := by simp [switchedDensity1396]
  rw [e]
  linarith [gridSum1396_one_le]

theorem switchedMass1396_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 96) (29 / 100) j x : ℝ) ≤
      (switchedDensity1396 j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass1396_le_zero hSW hη
  · exact switchedMass1396_le_one hSW hη

/-- `switchedMass1396_le` with `siegelWalfisz_proved`. Unconditional. -/
theorem switchedMass1396_le_proved (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (13 / 96) (29 / 100) j x : ℝ) ≤
      (switchedDensity1396 j + η) * (2 * x / Real.log x) :=
  switchedMass1396_le siegelWalfisz_proved j hη

/-! ### The margin with the grid densities -/

/-- **The margin with grid densities at `(13/96, 29/100)`**: the bracket exceeds twice the
switched part with `D₀`, `D₁` in place of `δ₁`, `δ₂` by at least `1/100` (doubled units;
`1/200` in the units of `chenMarginGen`), the full budget. Unconditional; a constant
comparison, not a count. The interval value of the excess is `≈ 0.010148` (doubled). -/
theorem chenMarginD1396_ge :
    1 / 100 + 2 * (6 * (13 / 96) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * switchedDensity1396 0 + switchedDensity1396 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (13 / 96)) -
        (∫ t in (13 / 96 : ℝ)..(29 / 100),
          ChenMargin.sieveF0 ((499 / 1000 - t) / (13 / 96)) / t) := by
  have e0 : switchedDensity1396 0 = 2697573 / 5000000 := by simp [switchedDensity1396]
  have e1 : switchedDensity1396 1 = 83197 / 2000000 := by simp [switchedDensity1396]
  have hF : ChenMargin.sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact ChenMargin.sieveF0_of_le (by norm_num)
  rw [ChenMargin1396.cm1396_S2_eq, ChenMargin1396.cm1396_arg, hF, e0, e1]
  have h1 := ChenMargin1396.cm1396_sieveSmallF0_ge
  have h2 := ChenMargin1396.cm1396_log_S2_le
  have h2' : Real.log (253054 / 67925) / (5988 / 1625) ≤ (1052159 / 800000 : ℝ) / (5988 / 1625) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.SwitchedGrid1396
