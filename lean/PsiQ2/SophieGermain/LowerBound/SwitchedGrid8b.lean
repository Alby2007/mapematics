import PsiQ2.SophieGermain.LowerBound.ChenMargin8b

/-!
# Brief 102, WS3: the density grids at `(α, β) = (1/8, 147/500)`, resolution `1/400`

**Conditional file** for the density bounds (`siegelWalfisz_obligation`, through
`SwitchedMassGen.switchedWGen_le_gridCol`); their `_proved` forms, the grid tables and the
margin are unconditional. The cover threshold is the frozen `201/200`
(`SwitchedMass.four_mul_add_three_lt_of`); every column's last row ends exactly at
`(201/200 − aᵢ)/2`, written with `min`:

* **`T₁` (`j = 0`)**: columns `aᵢ = min((50 + i)/400, 147/500)`, `i < 68`, covering
  `p₁ ∈ [x^{1/8}, x^{147/500})`; rows `min(max(147/500, (117 + k)/400), (201/200 − aᵢ)/2)`,
  `k ⩽ Kᵢ`, `Kᵢ = (119 − i)/2`. Grid sum `0.60082645…`, bounded by `D₀ = 1201653/2000000`.
* **`T₂` (`j = 1`)**: columns `aᵢ = max(147/500, (117 + i)/400)`, `i < 17`, covering
  `p₁ ∈ [x^{147/500}, x^{201/600})`; rows `min(max(aᵢ, (117 + i + k)/400), (201/200 − aᵢ)/2)`,
  starting at the column's own `aᵢ`, `Kᵢ = (52 − 3i)/2`. Grid sum `0.03696895…`, bounded by
  `D₁ = 36969/1000000`.

Every box has `a + b ⩽ 7/10`. `chenMarginD8b_ge`: the bracket at `(1/8, 147/500)` exceeds
twice the switched part computed with `D₀`, `D₁` by at least `3/200` (doubled units; `3/400`
in margin units), one and a half times the budget of `chenMarginD8_ge`. A constant
comparison, not a count.
-/

namespace PsiQ2.SwitchedGrid8b

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen

/-! ### The `T₁` grid -/

/-- Columns `aᵢ = min((50 + i)/400, 147/500)`. -/
noncomputable def gridB8a (i : ℕ) : ℝ := min ((50 + (i : ℝ)) / 400) (147 / 500)

/-- Rows of column `i`: `min(max(147/500, (117 + k)/400), (201/200 − aᵢ)/2)`. -/
noncomputable def gridB8b (i k : ℕ) : ℝ :=
  min (max (147 / 500) ((117 + (k : ℝ)) / 400)) ((201 / 200 - gridB8a i) / 2)

/-- Column `i` of the `T₁` grid has `(119 − i)/2` rows. -/
def gridB8K (i : ℕ) : ℕ := (119 - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def gridB8Col (i : ℕ) : ℝ := ∑ k ∈ range ((119 - i) / 2),
    (gridB8a (i + 1) / gridB8a i - 1) * (gridB8b i (k + 1) / gridB8b i k - 1) /
      (1 - gridB8a (i + 1) - gridB8b i (k + 1))

theorem gridB8a_zero : gridB8a 0 = 1 / 8 := by norm_num [gridB8a, min_def]

theorem gridB8a_last : gridB8a 68 = 147 / 500 := by norm_num [gridB8a, min_def]

theorem gridB8a_eq {i : ℕ} (hi : i < 68) : gridB8a i = (50 + (i : ℝ)) / 400 := by
  have : (i : ℝ) ≤ 67 := by exact_mod_cast (by omega : i ≤ 67)
  unfold gridB8a; exact min_eq_left (by linarith)

theorem gridB8a_le (i : ℕ) : gridB8a i ≤ 147 / 500 := min_le_right _ _

theorem gridB8a_pos (i : ℕ) : 0 < gridB8a i := lt_min (by positivity) (by norm_num)

theorem gridB8a_mono (i : ℕ) : gridB8a i ≤ gridB8a (i + 1) := by
  unfold gridB8a; push_cast; exact min_le_min (by linarith) le_rfl

theorem gridB8a_succ_le (i : ℕ) : gridB8a (i + 1) ≤ gridB8a i + 1 / 400 := by
  unfold gridB8a; push_cast
  rcases min_cases ((50 + (i : ℝ)) / 400) (147 / 500 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem gridB8b_le_cap (i k : ℕ) : gridB8b i k ≤ (201 / 200 - gridB8a i) / 2 :=
  min_le_right _ _

theorem gridB8b_pos (i k : ℕ) : 0 < gridB8b i k :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by linarith [gridB8a_le i])

theorem gridB8b_mono (i k : ℕ) : gridB8b i k ≤ gridB8b i (k + 1) := by
  unfold gridB8b; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem gridB8b_zero (i : ℕ) : gridB8b i 0 = 147 / 500 := by
  unfold gridB8b
  rw [Nat.cast_zero, max_eq_left (by norm_num), min_eq_left (by linarith [gridB8a_le i])]

/-- The last row of column `i` reaches the cover bound: `201/200 ⩽ aᵢ + 2·b_{i,Kᵢ}`. -/
theorem gridB8_cap {i : ℕ} (hi : i < 68) :
    201 / 200 ≤ gridB8a i + 2 * gridB8b i (gridB8K i) := by
  have hK : (118 : ℝ) ≤ 2 * (gridB8K i : ℝ) + i := by
    have : 118 ≤ 2 * gridB8K i + i := by unfold gridB8K; omega
    exact_mod_cast this
  have ha := gridB8a_eq hi
  have hm := le_max_right (147 / 500 : ℝ) ((117 + (gridB8K i : ℝ)) / 400)
  unfold gridB8b
  rcases min_cases (max (147 / 500 : ℝ) ((117 + (gridB8K i : ℝ)) / 400))
      ((201 / 200 - gridB8a i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem gridB8_hab : ∀ i ∈ range 68, ∀ k ∈ range (gridB8K i),
    gridB8a (i + 1) + gridB8b i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [gridB8a_succ_le i, gridB8b_le_cap i (k + 1), gridB8a_le i]

/-! ### The `T₂` grid, rows per column -/

/-- Columns `aᵢ = max(147/500, (117 + i)/400)`. -/
noncomputable def gridB8a2 (i : ℕ) : ℝ := max (147 / 500) ((117 + (i : ℝ)) / 400)

/-- Rows of column `i`: `min(max(aᵢ, (117 + i + k)/400), (201/200 − aᵢ)/2)`. -/
noncomputable def gridB8b2 (i k : ℕ) : ℝ :=
  min (max (gridB8a2 i) ((117 + (i : ℝ) + (k : ℝ)) / 400)) ((201 / 200 - gridB8a2 i) / 2)

/-- Column `i` of the `T₂` grid has `(52 − 3i)/2` rows. -/
def gridB8K2 (i : ℕ) : ℕ := (52 - 3 * i) / 2

/-- The column sums of the `T₂` grid. -/
noncomputable def gridB8Col2 (i : ℕ) : ℝ := ∑ k ∈ range ((52 - 3 * i) / 2),
    (gridB8a2 (i + 1) / gridB8a2 i - 1) * (gridB8b2 i (k + 1) / gridB8b2 i k - 1) /
      (1 - gridB8a2 (i + 1) - gridB8b2 i (k + 1))

theorem gridB8a2_zero : gridB8a2 0 = 147 / 500 := by norm_num [gridB8a2, max_def]

theorem gridB8a2_last : gridB8a2 17 = 201 / 600 := by norm_num [gridB8a2, max_def]

theorem gridB8a2_ge (i : ℕ) : (117 + (i : ℝ)) / 400 ≤ gridB8a2 i := le_max_right _ _

theorem gridB8a2_le {i : ℕ} (hi : i < 17) : gridB8a2 i ≤ 201 / 600 := by
  have : (i : ℝ) ≤ 16 := by exact_mod_cast (by omega : i ≤ 16)
  exact max_le (by norm_num) (by linarith)

theorem gridB8a2_pos (i : ℕ) : 0 < gridB8a2 i :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem gridB8a2_mono (i : ℕ) : gridB8a2 i ≤ gridB8a2 (i + 1) := by
  unfold gridB8a2; push_cast; exact max_le_max le_rfl (by linarith)

theorem gridB8a2_succ_le (i : ℕ) : gridB8a2 (i + 1) ≤ gridB8a2 i + 1 / 400 := by
  unfold gridB8a2; push_cast
  exact max_le (by linarith [le_max_left (147 / 500 : ℝ) ((117 + (i : ℝ)) / 400)])
    (by linarith [le_max_right (147 / 500 : ℝ) ((117 + (i : ℝ)) / 400)])

theorem gridB8b2_le_cap (i k : ℕ) : gridB8b2 i k ≤ (201 / 200 - gridB8a2 i) / 2 :=
  min_le_right _ _

theorem gridB8b2_pos {i : ℕ} (hi : i < 17) (k : ℕ) : 0 < gridB8b2 i k :=
  lt_min (lt_of_lt_of_le (gridB8a2_pos i) (le_max_left _ _))
    (by linarith [gridB8a2_le hi])

theorem gridB8b2_mono (i k : ℕ) : gridB8b2 i k ≤ gridB8b2 i (k + 1) := by
  unfold gridB8b2; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem gridB8b2_zero {i : ℕ} (hi : i < 17) : gridB8b2 i 0 = gridB8a2 i := by
  unfold gridB8b2
  rw [Nat.cast_zero, add_zero, max_eq_left (gridB8a2_ge i),
    min_eq_left (by linarith [gridB8a2_le hi])]

/-- The last row of `T₂` column `i` reaches the cover bound. -/
theorem gridB8_cap2 {i : ℕ} (hi : i < 17) :
    201 / 200 ≤ gridB8a2 i + 2 * gridB8b2 i (gridB8K2 i) := by
  have hK : (51 : ℝ) ≤ 2 * (gridB8K2 i : ℝ) + 3 * i := by
    have : 51 ≤ 2 * gridB8K2 i + 3 * i := by unfold gridB8K2; omega
    exact_mod_cast this
  have ha := gridB8a2_ge i
  have hm := le_max_right (gridB8a2 i) ((117 + (i : ℝ) + (gridB8K2 i : ℝ)) / 400)
  unfold gridB8b2
  rcases min_cases (max (gridB8a2 i) ((117 + (i : ℝ) + (gridB8K2 i : ℝ)) / 400))
      ((201 / 200 - gridB8a2 i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem gridB8_hab2 : ∀ i ∈ range 17, ∀ k ∈ range (gridB8K2 i),
    gridB8a2 (i + 1) + gridB8b2 i (k + 1) ≤ 7 / 10 := by
  intro i hi k _
  have hi' := Finset.mem_range.mp hi
  linarith [gridB8a2_succ_le i, gridB8b2_le_cap i (k + 1), gridB8a2_le hi']

/-! ### The column sums -/

theorem gridB8_col_0 : gridB8Col 0 ≤ 16004051 / 1000000000 := by
  have h0 : gridB8a 0 = (1 / 8 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 1 = (51 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_1 : gridB8Col 1 ≤ 3909527 / 250000000 := by
  have h0 : gridB8a 1 = (51 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 2 = (13 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_2 : gridB8Col 2 ≤ 15286267 / 1000000000 := by
  have h0 : gridB8a 2 = (13 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 3 = (53 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_3 : gridB8Col 3 ≤ 467071 / 31250000 := by
  have h0 : gridB8a 3 = (53 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 4 = (27 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_4 : gridB8Col 4 ≤ 1827361 / 125000000 := by
  have h0 : gridB8a 4 = (27 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 5 = (11 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_5 : gridB8Col 5 ≤ 14301999 / 1000000000 := by
  have h0 : gridB8a 5 = (11 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 6 = (7 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_6 : gridB8Col 6 ≤ 349911 / 25000000 := by
  have h0 : gridB8a 6 = (7 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 7 = (57 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_7 : gridB8Col 7 ≤ 1370021 / 100000000 := by
  have h0 : gridB8a 7 = (57 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 8 = (29 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_8 : gridB8Col 8 ≤ 13414199 / 1000000000 := by
  have h0 : gridB8a 8 = (29 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 9 = (59 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_9 : gridB8Col 9 ≤ 3284127 / 250000000 := by
  have h0 : gridB8a 9 = (59 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 10 = (3 / 20 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_10 : gridB8Col 10 ≤ 12868071 / 1000000000 := by
  have h0 : gridB8a 10 = (3 / 20 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 11 = (61 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_11 : gridB8Col 11 ≤ 6303537 / 500000000 := by
  have h0 : gridB8a 11 = (61 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 12 = (31 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_12 : gridB8Col 12 ≤ 6177243 / 500000000 := by
  have h0 : gridB8a 12 = (31 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 13 = (63 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_13 : gridB8Col 13 ≤ 12108569 / 1000000000 := by
  have h0 : gridB8a 13 = (63 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 14 = (4 / 25 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_14 : gridB8Col 14 ≤ 148379 / 12500000 := by
  have h0 : gridB8a 14 = (4 / 25 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 15 = (13 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_15 : gridB8Col 15 ≤ 727379 / 62500000 := by
  have h0 : gridB8a 15 = (13 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 16 = (33 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_16 : gridB8Col 16 ≤ 5706411 / 500000000 := by
  have h0 : gridB8a 16 = (33 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 17 = (67 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_17 : gridB8Col 17 ≤ 447719 / 40000000 := by
  have h0 : gridB8a 17 = (67 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 18 = (17 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_18 : gridB8Col 18 ≤ 2744891 / 250000000 := by
  have h0 : gridB8a 18 = (17 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 19 = (69 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_19 : gridB8Col 19 ≤ 10771019 / 1000000000 := by
  have h0 : gridB8a 19 = (69 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 20 = (7 / 40 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_20 : gridB8Col 20 ≤ 5284197 / 500000000 := by
  have h0 : gridB8a 20 = (7 / 40 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 21 = (71 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_21 : gridB8Col 21 ≤ 10370163 / 1000000000 := by
  have h0 : gridB8a 21 = (71 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 22 = (9 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_22 : gridB8Col 22 ≤ 2035479 / 200000000 := by
  have h0 : gridB8a 22 = (9 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 23 = (73 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_23 : gridB8Col 23 ≤ 4994299 / 500000000 := by
  have h0 : gridB8a 23 = (73 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 24 = (37 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_24 : gridB8Col 24 ≤ 4902427 / 500000000 := by
  have h0 : gridB8a 24 = (37 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 25 = (3 / 16 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_25 : gridB8Col 25 ≤ 75193 / 7812500 := by
  have h0 : gridB8a 25 = (3 / 16 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 26 = (19 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_26 : gridB8Col 26 ≤ 9449237 / 1000000000 := by
  have h0 : gridB8a 26 = (19 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 27 = (77 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_27 : gridB8Col 27 ≤ 371081 / 40000000 := by
  have h0 : gridB8a 27 = (77 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 28 = (39 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_28 : gridB8Col 28 ≤ 2277291 / 250000000 := by
  have h0 : gridB8a 28 = (39 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 29 = (79 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_29 : gridB8Col 29 ≤ 2236063 / 250000000 := by
  have h0 : gridB8a 29 = (79 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 30 = (1 / 5 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_30 : gridB8Col 30 ≤ 8783391 / 1000000000 := by
  have h0 : gridB8a 30 = (1 / 5 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 31 = (81 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_31 : gridB8Col 31 ≤ 8625201 / 1000000000 := by
  have h0 : gridB8a 31 = (81 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 32 = (41 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_32 : gridB8Col 32 ≤ 8470791 / 1000000000 := by
  have h0 : gridB8a 32 = (41 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 33 = (83 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_33 : gridB8Col 33 ≤ 8318801 / 1000000000 := by
  have h0 : gridB8a 33 = (83 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 34 = (21 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_34 : gridB8Col 34 ≤ 8170343 / 1000000000 := by
  have h0 : gridB8a 34 = (21 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 35 = (17 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_35 : gridB8Col 35 ≤ 8024077 / 1000000000 := by
  have h0 : gridB8a 35 = (17 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 36 = (43 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_36 : gridB8Col 36 ≤ 3940559 / 500000000 := by
  have h0 : gridB8a 36 = (43 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 37 = (87 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_37 : gridB8Col 37 ≤ 3870071 / 500000000 := by
  have h0 : gridB8a 37 = (87 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 38 = (11 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_38 : gridB8Col 38 ≤ 1900567 / 250000000 := by
  have h0 : gridB8a 38 = (11 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 39 = (89 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_39 : gridB8Col 39 ≤ 933273 / 125000000 := by
  have h0 : gridB8a 39 = (89 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 40 = (9 / 40 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_40 : gridB8Col 40 ≤ 916627 / 125000000 := by
  have h0 : gridB8a 40 = (9 / 40 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 41 = (91 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_41 : gridB8Col 41 ≤ 3600731 / 500000000 := by
  have h0 : gridB8a 41 = (91 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 42 = (23 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_42 : gridB8Col 42 ≤ 1768163 / 250000000 := by
  have h0 : gridB8a 42 = (23 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 43 = (93 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_43 : gridB8Col 43 ≤ 3472647 / 500000000 := by
  have h0 : gridB8a 43 = (93 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 44 = (47 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_44 : gridB8Col 44 ≤ 6820521 / 1000000000 := by
  have h0 : gridB8a 44 = (47 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 45 = (19 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_45 : gridB8Col 45 ≤ 6697051 / 1000000000 := by
  have h0 : gridB8a 45 = (19 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 46 = (6 / 25 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_46 : gridB8Col 46 ≤ 6576021 / 1000000000 := by
  have h0 : gridB8a 46 = (6 / 25 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 47 = (97 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_47 : gridB8Col 47 ≤ 1291231 / 200000000 := by
  have h0 : gridB8a 47 = (97 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 48 = (49 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_48 : gridB8Col 48 ≤ 1267719 / 200000000 := by
  have h0 : gridB8a 48 = (49 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 49 = (99 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_49 : gridB8Col 49 ≤ 622207 / 100000000 := by
  have h0 : gridB8a 49 = (99 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 50 = (1 / 4 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_50 : gridB8Col 50 ≤ 3053863 / 500000000 := by
  have h0 : gridB8a 50 = (1 / 4 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 51 = (101 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_51 : gridB8Col 51 ≤ 5994299 / 1000000000 := by
  have h0 : gridB8a 51 = (101 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 52 = (51 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_52 : gridB8Col 52 ≤ 5882937 / 1000000000 := by
  have h0 : gridB8a 52 = (51 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 53 = (103 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_53 : gridB8Col 53 ≤ 288619 / 50000000 := by
  have h0 : gridB8a 53 = (103 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 54 = (13 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_54 : gridB8Col 54 ≤ 5663781 / 1000000000 := by
  have h0 : gridB8a 54 = (13 / 50 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 55 = (21 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_55 : gridB8Col 55 ≤ 2777941 / 500000000 := by
  have h0 : gridB8a 55 = (21 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 56 = (53 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_56 : gridB8Col 56 ≤ 2724921 / 500000000 := by
  have h0 : gridB8a 56 = (53 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 57 = (107 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_57 : gridB8Col 57 ≤ 1068881 / 200000000 := by
  have h0 : gridB8a 57 = (107 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 58 = (27 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_58 : gridB8Col 58 ≤ 1310183 / 250000000 := by
  have h0 : gridB8a 58 = (27 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 59 = (109 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_59 : gridB8Col 59 ≤ 513757 / 100000000 := by
  have h0 : gridB8a 59 = (109 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 60 = (11 / 40 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_60 : gridB8Col 60 ≤ 2518043 / 500000000 := by
  have h0 : gridB8a 60 = (11 / 40 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 61 = (111 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_61 : gridB8Col 61 ≤ 197401 / 40000000 := by
  have h0 : gridB8a 61 = (111 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 62 = (7 / 25 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_62 : gridB8Col 62 ≤ 4835561 / 1000000000 := by
  have h0 : gridB8a 62 = (7 / 25 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 63 = (113 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_63 : gridB8Col 63 ≤ 2368219 / 500000000 := by
  have h0 : gridB8a 63 = (113 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 64 = (57 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_64 : gridB8Col 64 ≤ 927767 / 200000000 := by
  have h0 : gridB8a 64 = (57 / 200 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 65 = (23 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_65 : gridB8Col 65 ≤ 2270747 / 500000000 := by
  have h0 : gridB8a 65 = (23 / 80 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 66 = (29 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_66 : gridB8Col 66 ≤ 2222801 / 500000000 := by
  have h0 : gridB8a 66 = (29 / 100 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 67 = (117 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col_67 : gridB8Col 67 ≤ 2603051 / 1000000000 := by
  have h0 : gridB8a 67 = (117 / 400 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  have h1 : gridB8a 68 = (147 / 500 : ℝ) := by norm_num [gridB8a, max_def, min_def]
  simp only [gridB8Col, gridB8b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_0 : gridB8Col2 0 ≤ 106903 / 62500000 := by
  have h0 : gridB8a2 0 = (147 / 500 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 1 = (59 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_1 : gridB8Col2 1 ≤ 4184837 / 1000000000 := by
  have h0 : gridB8a2 1 = (59 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 2 = (119 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_2 : gridB8Col2 2 ≤ 195693 / 50000000 := by
  have h0 : gridB8a2 2 = (119 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 3 = (3 / 10 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_3 : gridB8Col2 3 ≤ 364533 / 100000000 := by
  have h0 : gridB8a2 3 = (3 / 10 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 4 = (121 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_4 : gridB8Col2 4 ≤ 27023 / 8000000 := by
  have h0 : gridB8a2 4 = (121 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 5 = (61 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_5 : gridB8Col2 5 ≤ 15563 / 5000000 := by
  have h0 : gridB8a2 5 = (61 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 6 = (123 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_6 : gridB8Col2 6 ≤ 2848133 / 1000000000 := by
  have h0 : gridB8a2 6 = (123 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 7 = (31 / 100 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_7 : gridB8Col2 7 ≤ 1292793 / 500000000 := by
  have h0 : gridB8a2 7 = (31 / 100 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 8 = (5 / 16 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_8 : gridB8Col2 8 ≤ 1161791 / 500000000 := by
  have h0 : gridB8a2 8 = (5 / 16 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 9 = (63 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_9 : gridB8Col2 9 ≤ 2063243 / 1000000000 := by
  have h0 : gridB8a2 9 = (63 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 10 = (127 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_10 : gridB8Col2 10 ≤ 360637 / 200000000 := by
  have h0 : gridB8a2 10 = (127 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 11 = (8 / 25 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_11 : gridB8Col2 11 ≤ 1544539 / 1000000000 := by
  have h0 : gridB8a2 11 = (8 / 25 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 12 = (129 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_12 : gridB8Col2 12 ≤ 257183 / 200000000 := by
  have h0 : gridB8a2 12 = (129 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 13 = (13 / 40 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_13 : gridB8Col2 13 ≤ 1028451 / 1000000000 := by
  have h0 : gridB8a2 13 = (13 / 40 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 14 = (131 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_14 : gridB8Col2 14 ≤ 770747 / 1000000000 := by
  have h0 : gridB8a2 14 = (131 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 15 = (33 / 100 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_15 : gridB8Col2 15 ≤ 10279 / 20000000 := by
  have h0 : gridB8a2 15 = (33 / 100 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 16 = (133 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem gridB8_col2_16 : gridB8Col2 16 ≤ 5133 / 20000000 := by
  have h0 : gridB8a2 16 = (133 / 400 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  have h1 : gridB8a2 17 = (67 / 200 : ℝ) := by norm_num [gridB8a2, max_def, min_def]
  simp only [gridB8Col2, gridB8b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

/-- **The `T₁` grid sum**: `0.60082645… ⩽ D₀ = 2697573/5000000`. -/
theorem gridSumB8_zero_le :
    gridSumCol gridB8a gridB8b 68 gridB8K ≤ 1201653 / 2000000 := by
  have h : gridSumCol gridB8a gridB8b 68 gridB8K = ∑ i ∈ range 68, gridB8Col i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [gridB8_col_0, gridB8_col_1, gridB8_col_2, gridB8_col_3, gridB8_col_4, gridB8_col_5,
    gridB8_col_6, gridB8_col_7, gridB8_col_8, gridB8_col_9, gridB8_col_10, gridB8_col_11,
    gridB8_col_12, gridB8_col_13, gridB8_col_14, gridB8_col_15, gridB8_col_16, gridB8_col_17,
    gridB8_col_18, gridB8_col_19, gridB8_col_20, gridB8_col_21, gridB8_col_22, gridB8_col_23,
    gridB8_col_24, gridB8_col_25, gridB8_col_26, gridB8_col_27, gridB8_col_28, gridB8_col_29,
    gridB8_col_30, gridB8_col_31, gridB8_col_32, gridB8_col_33, gridB8_col_34, gridB8_col_35,
    gridB8_col_36, gridB8_col_37, gridB8_col_38, gridB8_col_39, gridB8_col_40, gridB8_col_41,
    gridB8_col_42, gridB8_col_43, gridB8_col_44, gridB8_col_45, gridB8_col_46, gridB8_col_47,
    gridB8_col_48, gridB8_col_49, gridB8_col_50, gridB8_col_51, gridB8_col_52, gridB8_col_53,
    gridB8_col_54, gridB8_col_55, gridB8_col_56, gridB8_col_57, gridB8_col_58, gridB8_col_59,
    gridB8_col_60, gridB8_col_61, gridB8_col_62, gridB8_col_63, gridB8_col_64, gridB8_col_65,
    gridB8_col_66, gridB8_col_67]

/-- **The `T₂` grid sum**: `0.03696895… ⩽ D₁ = 83197/2000000`. -/
theorem gridSumB8_one_le :
    gridSumCol gridB8a2 gridB8b2 17 gridB8K2 ≤ 36969 / 1000000 := by
  have h : gridSumCol gridB8a2 gridB8b2 17 gridB8K2 = ∑ i ∈ range 17, gridB8Col2 i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [gridB8_col2_0, gridB8_col2_1, gridB8_col2_2, gridB8_col2_3, gridB8_col2_4,
    gridB8_col2_5, gridB8_col2_6, gridB8_col2_7, gridB8_col2_8, gridB8_col2_9, gridB8_col2_10,
    gridB8_col2_11, gridB8_col2_12, gridB8_col2_13, gridB8_col2_14, gridB8_col2_15, gridB8_col2_16]

/-! ### The covers -/

/-- **The `T₁` cover** at `(1/8, 147/500)`: eventually every triple of `T₁` has `p₁` in a
column `i < 68` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem coverB8_zero : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (1 / 8) (147 / 500) 0 x,
    ∃ i ∈ range 68, ∃ k ∈ range (gridB8K i),
      t.1 ∈ piece gridB8a x i ∧ t.2.1 ∈ piece (gridB8b i) x k := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hz1, hy1, hy2, hN, -⟩ := mem_switchedTriplesGen_zero.mp htm
  rw [le_zGen_iff] at hz1
  rw [lt_yGen_iff] at hy1
  rw [le_yGen_iff] at hy2
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece gridB8a hp1 68
    (by rw [gridB8a_zero]; exact hz1) (by rw [gridB8a_last]; exact hy1)
  have hi68 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (gridB8b i) hp2 (gridB8K i)
    (by rw [gridB8b_zero i]; exact hy2)
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := four_mul_add_three_lt_of hx1 h4 hai hcon (gridB8_cap hi68)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover** at `(1/8, 147/500)`: eventually every triple of `T₂` has `p₁` in a
column `i < 17` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem coverB8_one : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (1 / 8) (147 / 500) 1 x,
    ∃ i ∈ range 17, ∃ k ∈ range (gridB8K2 i),
      t.1 ∈ piece gridB8a2 x i ∧ t.2.1 ∈ piece (gridB8b2 i) x k := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece gridB8a2 hp1 17
    (by rw [gridB8a2_zero]; exact hy1)
    (by
      by_contra hcon
      rw [not_lt, gridB8a2_last] at hcon
      have := four_mul_add_three_lt_of hx1 h4 hcon (hcon.trans h12') (by norm_num)
      linarith)
  have hi17 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (gridB8b2 i) hp2 (gridB8K2 i)
    (by rw [gridB8b2_zero hi17]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := four_mul_add_three_lt_of hx1 h4 hai hcon (gridB8_cap2 hi17)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bounds -/

/-- The grid densities at `(1/8, 147/500)`: `D₀ = 2697573/5000000` for `T₁` and
`D₁ = 83197/2000000` for `T₂`. -/
noncomputable def switchedDensity8b (j : Fin 2) : ℝ :=
  if j = 0 then 1201653 / 2000000 else 36969 / 1000000

theorem switchedDensity8b_nonneg (j : Fin 2) : 0 ≤ switchedDensity8b j := by
  unfold switchedDensity8b; split_ifs <;> norm_num

/-- **The `T₁` mass at `(1/8, 147/500)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₀ ⩽ (D₀ + η)·2x/log x`. -/
theorem switchedMass8b_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (147 / 500) 0 x : ℝ) ≤
      (switchedDensity8b 0 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (1 / 8) (147 / 500) 0 gridB8a gridB8b 68 gridB8K
    (fun i _ => ⟨gridB8a_pos i, gridB8a_mono i⟩)
    (fun i _ k _ => ⟨gridB8b_pos i k, gridB8b_mono i k⟩)
    gridB8_hab coverB8_zero hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity8b 0 = 1201653 / 2000000 := by simp [switchedDensity8b]
  rw [e]
  linarith [gridSumB8_zero_le]

/-- **The `T₂` mass at `(1/8, 147/500)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₁ ⩽ (D₁ + η)·2x/log x`. -/
theorem switchedMass8b_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (147 / 500) 1 x : ℝ) ≤
      (switchedDensity8b 1 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (1 / 8) (147 / 500) 1 gridB8a2 gridB8b2 17
    gridB8K2 (fun i _ => ⟨gridB8a2_pos i, gridB8a2_mono i⟩)
    (fun i hi k _ => ⟨gridB8b2_pos (Finset.mem_range.mp hi) k, gridB8b2_mono i k⟩)
    gridB8_hab2 coverB8_one hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity8b 1 = 36969 / 1000000 := by simp [switchedDensity8b]
  rw [e]
  linarith [gridSumB8_one_le]

theorem switchedMass8b_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (147 / 500) j x : ℝ) ≤
      (switchedDensity8b j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass8b_le_zero hSW hη
  · exact switchedMass8b_le_one hSW hη

/-- `switchedMass8b_le` with `siegelWalfisz_proved`. Unconditional. -/
theorem switchedMass8b_le_proved (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (147 / 500) j x : ℝ) ≤
      (switchedDensity8b j + η) * (2 * x / Real.log x) :=
  switchedMass8b_le siegelWalfisz_proved j hη

/-! ### The margin with the grid densities -/

/-- **The margin with grid densities at `(1/8, 147/500)`**: the bracket exceeds twice the
switched part with `D₀`, `D₁` in place of `δ₁`, `δ₂` by at least `3/200` (doubled units;
`3/400` in the units of `chenMarginGen`), one and a half times the full
budget. Unconditional; a constant
comparison, not a count. The interval value of the excess is `≈ 0.015182` (doubled). -/
theorem chenMarginD8b_ge :
    3 / 200 + 2 * (6 * (1 / 8) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * switchedDensity8b 0 + switchedDensity8b 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (1 / 8)) -
        (∫ t in (1 / 8 : ℝ)..(147 / 500),
          ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) := by
  have e0 : switchedDensity8b 0 = 1201653 / 2000000 := by simp [switchedDensity8b]
  have e1 : switchedDensity8b 1 = 36969 / 1000000 := by simp [switchedDensity8b]
  have hF : ChenMargin.sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact ChenMargin.sieveF0_of_le (by norm_num)
  rw [ChenMargin8b.cm8b_S2_eq, ChenMargin8b.cm8b_arg, hF, e0, e1]
  have h1 := ChenMargin8b.cm8b_sieveSmallF0_ge
  have h2 := ChenMargin8b.cm8b_log_S2_le
  have h2' : Real.log (109956 / 25625) / (499 / 125) ≤ (29130237 / 20000000 : ℝ) / (499 / 125) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.SwitchedGrid8b
