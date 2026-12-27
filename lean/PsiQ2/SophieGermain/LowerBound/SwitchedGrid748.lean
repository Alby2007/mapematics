import PsiQ2.SophieGermain.LowerBound.ChenMargin748
import PsiQ2.SophieGermain.LowerBound.ChenCover5

/-!
# Brief 116: the density grids at `(α, β) = (7 / 48, 287 / 1000)`, resolution `1/750`

**Generated** by `tools/chen_exponent/grids116.py` (`emit 748`); not hand-typed.
**Conditional file** for the density bounds (`siegelWalfisz_obligation`, through
`SwitchedMassGen.switchedWGen_le_gridCol`); their `_proved` forms, the grid tables and the
margin are unconditional. The cover threshold is `100001 / 100000` (`ChenCover5`), and every column's
last row ends exactly at `(100001 / 100000 − aᵢ)/2`, written with `min`, so that one generic argument
covers every cell:

* **`T₁` (`j = 0`)**: columns `aᵢ = min(max(7 / 48, (109 + i)/750), 287 / 1000)`, `i < 107`, covering
  `p₁ ∈ [x^{7 / 48}, x^{287 / 1000})`; rows `min(max(287 / 1000, (215 + k)/750), (100001 / 100000 − aᵢ)/2)`, `k ⩽ Kᵢ`,
  `Kᵢ = (213 − i)/2`. Grid sum `0.4827506…`, bounded by `D₀ = 2413753 / 5000000`.
* **`T₂` (`j = 1`)**: columns `aᵢ = min(max(287 / 1000, (215 + i)/750), 100001 / 300000)`, `i < 36`, covering
  `p₁ ∈ [x^{287 / 1000}, x^{100001 / 300000})`; rows `min(max(aᵢ, (215 + i + k)/750), (100001 / 100000 − aᵢ)/2)`, starting
  at the column's own `aᵢ`, `Kᵢ = (107 − 3i)/2`. Grid sum `0.0457154…`, bounded by `D₁ = 228577 / 5000000`.

The column sums are certified as rationals by `norm_num`, one lemma per column; the values
are exact rationals computed by the generator from the same definitions. Every box has
`a + b ⩽ 7/10`. 9505 cells in 143 columns.

`chenMarginD748_ge`: the bracket at `(7 / 48, 287 / 1000)` exceeds twice the switched part computed
with `D₀`, `D₁` by at least `21 / 10000` (doubled units), `21/100` of Theorem 41's budget (`1/100`). A constant comparison, not a
count.
-/

namespace PsiQ2.SwitchedGrid748

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen
  PsiQ2.ChenNumericsGen

/-! ### The `T₁` grid -/

/-- Columns `aᵢ = min(max(7 / 48, (109 + i)/750), 287 / 1000)`. -/
noncomputable def grid748a (i : ℕ) : ℝ :=
  min (max (7 / 48) ((109 + (i : ℝ)) / 750)) (287 / 1000)

/-- Rows of column `i`: `min(max(287 / 1000, (215 + k)/750), (100001 / 100000 − aᵢ)/2)`. -/
noncomputable def grid748b (i k : ℕ) : ℝ :=
  min (max (287 / 1000) ((215 + (k : ℝ)) / 750)) ((100001 / 100000 - grid748a i) / 2)

/-- Column `i` of the `T₁` grid has `(213 − i)/2` rows. -/
def grid748K (i : ℕ) : ℕ := (213 - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def grid748Col (i : ℕ) : ℝ := ∑ k ∈ range ((213 - i) / 2),
    (grid748a (i + 1) / grid748a i - 1) * (grid748b i (k + 1) / grid748b i k - 1) /
      (1 - grid748a (i + 1) - grid748b i (k + 1))

theorem grid748a_zero : grid748a 0 = 7 / 48 := by norm_num [grid748a, max_def, min_def]

theorem grid748a_last : grid748a 107 = 287 / 1000 := by norm_num [grid748a, max_def, min_def]

theorem grid748a_ge {i : ℕ} (hi : i < 107) : (109 + (i : ℝ)) / 750 ≤ grid748a i := by
  have : (i : ℝ) ≤ 106 := by exact_mod_cast (by omega : i ≤ 106)
  unfold grid748a
  exact le_min (le_max_right _ _) (by linarith)

theorem grid748a_le (i : ℕ) : grid748a i ≤ 287 / 1000 := min_le_right _ _

theorem grid748a_pos (i : ℕ) : 0 < grid748a i :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)

theorem grid748a_mono (i : ℕ) : grid748a i ≤ grid748a (i + 1) := by
  unfold grid748a; push_cast
  exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid748a_succ_le (i : ℕ) : grid748a (i + 1) ≤ grid748a i + 1 / 750 := by
  unfold grid748a; push_cast
  rcases min_cases (max (7 / 48 : ℝ) ((109 + (i : ℝ)) / 750)) (287 / 1000 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h]
  · exact (min_le_left _ _).trans
      (max_le (by linarith [le_max_left (7 / 48 : ℝ) ((109 + (i : ℝ)) / 750)])
        (by linarith [le_max_right (7 / 48 : ℝ) ((109 + (i : ℝ)) / 750)]))
  · exact (min_le_right _ _).trans (by linarith)

theorem grid748b_le_cap (i k : ℕ) : grid748b i k ≤ (100001 / 100000 - grid748a i) / 2 :=
  min_le_right _ _

theorem grid748b_pos (i k : ℕ) : 0 < grid748b i k :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by linarith [grid748a_le i])

theorem grid748b_mono (i k : ℕ) : grid748b i k ≤ grid748b i (k + 1) := by
  unfold grid748b; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid748b_zero (i : ℕ) : grid748b i 0 = 287 / 1000 := by
  unfold grid748b
  simp only [Nat.cast_zero, add_zero]
  rw [max_eq_left (by norm_num)]
  exact min_eq_left (by linarith [grid748a_le i])

/-- The last row of column `i` reaches the cover bound: `100001 / 100000 ⩽ aᵢ + 2·b_{i,Kᵢ}`. -/
theorem grid748_cap {i : ℕ} (hi : i < 107) :
    100001 / 100000 ≤ grid748a i + 2 * grid748b i (grid748K i) := by
  have hK : (212 : ℝ) ≤ 2 * (grid748K i : ℝ) + i := by
    have : 212 ≤ 2 * grid748K i + i := by unfold grid748K; omega
    exact_mod_cast this
  have ha := grid748a_ge hi
  unfold grid748b
  rcases min_cases (max (287 / 1000 : ℝ) ((215 + (grid748K i : ℝ)) / 750))
      ((100001 / 100000 - grid748a i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [le_max_right (287 / 1000 : ℝ) ((215 + (grid748K i : ℝ)) / 750)]
  · linarith

theorem grid748_hab : ∀ i ∈ range 107, ∀ k ∈ range (grid748K i),
    grid748a (i + 1) + grid748b i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [grid748a_succ_le i, grid748b_le_cap i (k + 1), grid748a_le i]

/-! ### The `T₂` grid, rows per column -/

/-- Columns `aᵢ = min(max(287 / 1000, (215 + i)/750), 100001 / 300000)`. -/
noncomputable def grid748a2 (i : ℕ) : ℝ := min (max (287 / 1000) ((215 + (i : ℝ)) / 750)) (100001 / 300000)

/-- Rows of column `i`: `min(max(aᵢ, (215 + i + k)/750), (100001 / 100000 − aᵢ)/2)`, from the column's
own `aᵢ`. -/
noncomputable def grid748b2 (i k : ℕ) : ℝ :=
  min (max (grid748a2 i) ((215 + (i : ℝ) + (k : ℝ)) / 750)) ((100001 / 100000 - grid748a2 i) / 2)

/-- Column `i` of the `T₂` grid has `(107 − 3i)/2` rows. -/
def grid748K2 (i : ℕ) : ℕ := (107 - 3 * i) / 2

/-- The column sums of the `T₂` grid. -/
noncomputable def grid748Col2 (i : ℕ) : ℝ := ∑ k ∈ range ((107 - 3 * i) / 2),
    (grid748a2 (i + 1) / grid748a2 i - 1) * (grid748b2 i (k + 1) / grid748b2 i k - 1) /
      (1 - grid748a2 (i + 1) - grid748b2 i (k + 1))

theorem grid748a2_zero : grid748a2 0 = 287 / 1000 := by norm_num [grid748a2, max_def, min_def]

theorem grid748a2_last : grid748a2 36 = 100001 / 300000 := by norm_num [grid748a2, max_def, min_def]

theorem grid748a2_le (i : ℕ) : grid748a2 i ≤ 100001 / 300000 := min_le_right _ _

theorem grid748a2_eq {i : ℕ} (hi : i < 36) :
    grid748a2 i = max (287 / 1000) ((215 + (i : ℝ)) / 750) := by
  have : (i : ℝ) ≤ 35 := by exact_mod_cast (by omega : i ≤ 35)
  unfold grid748a2; exact min_eq_left (max_le (by norm_num) (by linarith))

theorem grid748a2_ge {i : ℕ} (hi : i < 36) : (215 + (i : ℝ)) / 750 ≤ grid748a2 i := by
  rw [grid748a2_eq hi]; exact le_max_right _ _

theorem grid748a2_pos (i : ℕ) : 0 < grid748a2 i :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)

theorem grid748a2_mono (i : ℕ) : grid748a2 i ≤ grid748a2 (i + 1) := by
  unfold grid748a2; push_cast
  exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid748a2_succ_le (i : ℕ) : grid748a2 (i + 1) ≤ grid748a2 i + 1 / 750 := by
  unfold grid748a2; push_cast
  rcases min_cases (max (287 / 1000 : ℝ) ((215 + (i : ℝ)) / 750)) (100001 / 300000 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h]
  · exact (min_le_left _ _).trans
      (max_le (by linarith [le_max_left (287 / 1000 : ℝ) ((215 + (i : ℝ)) / 750)])
        (by linarith [le_max_right (287 / 1000 : ℝ) ((215 + (i : ℝ)) / 750)]))
  · exact (min_le_right _ _).trans (by linarith)

theorem grid748b2_le_cap (i k : ℕ) : grid748b2 i k ≤ (100001 / 100000 - grid748a2 i) / 2 :=
  min_le_right _ _

theorem grid748b2_pos (i k : ℕ) : 0 < grid748b2 i k :=
  lt_min (lt_of_lt_of_le (grid748a2_pos i) (le_max_left _ _)) (by linarith [grid748a2_le i])

theorem grid748b2_mono (i k : ℕ) : grid748b2 i k ≤ grid748b2 i (k + 1) := by
  unfold grid748b2; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid748b2_zero {i : ℕ} (hi : i < 36) : grid748b2 i 0 = grid748a2 i := by
  have hge := grid748a2_ge hi
  unfold grid748b2
  simp only [Nat.cast_zero, add_zero]
  rw [max_eq_left hge]
  exact min_eq_left (by linarith [grid748a2_le i])

/-- The last row of `T₂` column `i` reaches the cover bound. -/
theorem grid748_cap2 {i : ℕ} (hi : i < 36) :
    100001 / 100000 ≤ grid748a2 i + 2 * grid748b2 i (grid748K2 i) := by
  have hK : (106 : ℝ) ≤ 2 * (grid748K2 i : ℝ) + 3 * i := by
    have : 106 ≤ 2 * grid748K2 i + 3 * i := by unfold grid748K2; omega
    exact_mod_cast this
  have hge := grid748a2_ge hi
  unfold grid748b2
  rcases min_cases (max (grid748a2 i) ((215 + (i : ℝ) + (grid748K2 i : ℝ)) / 750))
      ((100001 / 100000 - grid748a2 i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [le_max_right (grid748a2 i) ((215 + (i : ℝ) + (grid748K2 i : ℝ)) / 750)]
  · linarith

theorem grid748_hab2 : ∀ i ∈ range 36, ∀ k ∈ range (grid748K2 i),
    grid748a2 (i + 1) + grid748b2 i (k + 1) ≤ 7 / 10 := by
  intro i _ k _
  linarith [grid748a2_succ_le i, grid748b2_le_cap i (k + 1), grid748a2_le i]

/-! ### The column sums -/

theorem grid748_col_0 : grid748Col 0 ≤ 4579601 / 1000000000 := by
  have h0 : grid748a 0 = (7 / 48 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 1 = (11 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_1 : grid748Col 1 ≤ 728457 / 100000000 := by
  have h0 : grid748a 1 = (11 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 2 = (37 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_2 : grid748Col 2 ≤ 3602593 / 500000000 := by
  have h0 : grid748a 2 = (37 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 3 = (56 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_3 : grid748Col 3 ≤ 356361 / 50000000 := by
  have h0 : grid748a 3 = (56 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 4 = (113 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_4 : grid748Col 4 ≤ 7050431 / 1000000000 := by
  have h0 : grid748a 4 = (113 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 5 = (19 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_5 : grid748Col 5 ≤ 6974989 / 1000000000 := by
  have h0 : grid748a 5 = (19 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 6 = (23 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_6 : grid748Col 6 ≤ 6900657 / 1000000000 := by
  have h0 : grid748a 6 = (23 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 7 = (58 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_7 : grid748Col 7 ≤ 3413803 / 500000000 := by
  have h0 : grid748a 7 = (58 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 8 = (39 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_8 : grid748Col 8 ≤ 6755603 / 1000000000 := by
  have h0 : grid748a 8 = (39 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 9 = (59 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_9 : grid748Col 9 ≤ 6684819 / 1000000000 := by
  have h0 : grid748a 9 = (59 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 10 = (119 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_10 : grid748Col 10 ≤ 413439 / 62500000 := by
  have h0 : grid748a 10 = (119 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 11 = (4 / 25 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_11 : grid748Col 11 ≤ 6546391 / 1000000000 := by
  have h0 : grid748a 11 = (4 / 25 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 12 = (121 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_12 : grid748Col 12 ≤ 3239347 / 500000000 := by
  have h0 : grid748a 12 = (121 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 13 = (61 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_13 : grid748Col 13 ≤ 6412103 / 1000000000 := by
  have h0 : grid748a 13 = (61 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 14 = (41 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_14 : grid748Col 14 ≤ 3173199 / 500000000 := by
  have h0 : grid748a 14 = (41 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 15 = (62 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_15 : grid748Col 15 ≤ 6281749 / 1000000000 := by
  have h0 : grid748a 15 = (62 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 16 = (1 / 6 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_16 : grid748Col 16 ≤ 388621 / 62500000 := by
  have h0 : grid748a 16 = (1 / 6 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 17 = (21 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_17 : grid748Col 17 ≤ 3077567 / 500000000 := by
  have h0 : grid748a 17 = (21 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 18 = (127 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_18 : grid748Col 18 ≤ 6093123 / 1000000000 := by
  have h0 : grid748a 18 = (127 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 19 = (64 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_19 : grid748Col 19 ≤ 6032077 / 1000000000 := by
  have h0 : grid748a 19 = (64 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 20 = (43 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_20 : grid748Col 20 ≤ 5971781 / 1000000000 := by
  have h0 : grid748a 20 = (43 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 21 = (13 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_21 : grid748Col 21 ≤ 5912409 / 1000000000 := by
  have h0 : grid748a 21 = (13 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 22 = (131 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_22 : grid748Col 22 ≤ 5853747 / 1000000000 := by
  have h0 : grid748a 22 = (131 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 23 = (22 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_23 : grid748Col 23 ≤ 5795969 / 1000000000 := by
  have h0 : grid748a 23 = (22 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 24 = (133 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_24 : grid748Col 24 ≤ 358679 / 62500000 := by
  have h0 : grid748a 24 = (133 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 25 = (67 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_25 : grid748Col 25 ≤ 5682607 / 1000000000 := by
  have h0 : grid748a 25 = (67 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 26 = (9 / 50 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_26 : grid748Col 26 ≤ 5626987 / 1000000000 := by
  have h0 : grid748a 26 = (9 / 50 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 27 = (68 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_27 : grid748Col 27 ≤ 278609 / 50000000 := by
  have h0 : grid748a 27 = (68 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 28 = (137 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_28 : grid748Col 28 ≤ 2758989 / 500000000 := by
  have h0 : grid748a 28 = (137 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 29 = (23 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_29 : grid748Col 29 ≤ 1092911 / 200000000 := by
  have h0 : grid748a 29 = (23 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 30 = (139 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_30 : grid748Col 30 ≤ 5411707 / 1000000000 := by
  have h0 : grid748a 30 = (139 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 31 = (14 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_31 : grid748Col 31 ≤ 5359607 / 1000000000 := by
  have h0 : grid748a 31 = (14 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 32 = (47 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_32 : grid748Col 32 ≤ 5308051 / 1000000000 := by
  have h0 : grid748a 32 = (47 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 33 = (71 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_33 : grid748Col 33 ≤ 2628607 / 500000000 := by
  have h0 : grid748a 33 = (71 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 34 = (143 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_34 : grid748Col 34 ≤ 1041379 / 200000000 := by
  have h0 : grid748a 34 = (143 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 35 = (24 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_35 : grid748Col 35 ≤ 2578633 / 500000000 := by
  have h0 : grid748a 35 = (24 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 36 = (29 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_36 : grid748Col 36 ≤ 159629 / 31250000 := by
  have h0 : grid748a 36 = (29 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 37 = (73 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_37 : grid748Col 37 ≤ 1011931 / 200000000 := by
  have h0 : grid748a 37 = (73 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 38 = (49 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_38 : grid748Col 38 ≤ 5011647 / 1000000000 := by
  have h0 : grid748a 38 = (49 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 39 = (74 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_39 : grid748Col 39 ≤ 4964279 / 1000000000 := by
  have h0 : grid748a 39 = (74 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 40 = (149 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_40 : grid748Col 40 ≤ 2458677 / 500000000 := by
  have h0 : grid748a 40 = (149 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 41 = (1 / 5 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_41 : grid748Col 41 ≤ 974209 / 200000000 := by
  have h0 : grid748a 41 = (1 / 5 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 42 = (151 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_42 : grid748Col 42 ≤ 965031 / 200000000 := by
  have h0 : grid748a 42 = (151 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 43 = (76 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_43 : grid748Col 43 ≤ 238993 / 50000000 := by
  have h0 : grid748a 43 = (76 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 44 = (51 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_44 : grid748Col 44 ≤ 4734963 / 1000000000 := by
  have h0 : grid748a 44 = (51 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 45 = (77 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_45 : grid748Col 45 ≤ 2345319 / 500000000 := by
  have h0 : grid748a 45 = (77 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 46 = (31 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_46 : grid748Col 46 ≤ 1161673 / 250000000 := by
  have h0 : grid748a 46 = (31 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 47 = (26 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_47 : grid748Col 47 ≤ 4603297 / 1000000000 := by
  have h0 : grid748a 47 = (26 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 48 = (157 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_48 : grid748Col 48 ≤ 4560263 / 1000000000 := by
  have h0 : grid748a 48 = (157 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 49 = (79 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_49 : grid748Col 49 ≤ 4517761 / 1000000000 := by
  have h0 : grid748a 49 = (79 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 50 = (53 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_50 : grid748Col 50 ≤ 11189 / 2500000 := by
  have h0 : grid748a 50 = (53 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 51 = (16 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_51 : grid748Col 51 ≤ 4433953 / 1000000000 := by
  have h0 : grid748a 51 = (16 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 52 = (161 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_52 : grid748Col 52 ≤ 4392631 / 1000000000 := by
  have h0 : grid748a 52 = (161 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 53 = (27 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_53 : grid748Col 53 ≤ 870361 / 200000000 := by
  have h0 : grid748a 53 = (27 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 54 = (163 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_54 : grid748Col 54 ≤ 2155643 / 500000000 := by
  have h0 : grid748a 54 = (163 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 55 = (82 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_55 : grid748Col 55 ≤ 266953 / 62500000 := by
  have h0 : grid748a 55 = (82 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 56 = (11 / 50 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_56 : grid748Col 56 ≤ 4231501 / 1000000000 := by
  have h0 : grid748a 56 = (11 / 50 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 57 = (83 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_57 : grid748Col 57 ≤ 2096109 / 500000000 := by
  have h0 : grid748a 57 = (83 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 58 = (167 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_58 : grid748Col 58 ≤ 1038303 / 250000000 := by
  have h0 : grid748a 58 = (167 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 59 = (28 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_59 : grid748Col 59 ≤ 2057327 / 500000000 := by
  have h0 : grid748a 59 = (28 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 60 = (169 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_60 : grid748Col 60 ≤ 4076359 / 1000000000 := by
  have h0 : grid748a 60 = (169 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 61 = (17 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_61 : grid748Col 61 ≤ 4038499 / 1000000000 := by
  have h0 : grid748a 61 = (17 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 62 = (57 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_62 : grid748Col 62 ≤ 2000443 / 500000000 := by
  have h0 : grid748a 62 = (57 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 63 = (86 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_63 : grid748Col 63 ≤ 1981847 / 500000000 := by
  have h0 : grid748a 63 = (86 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 64 = (173 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_64 : grid748Col 64 ≤ 1963369 / 500000000 := by
  have h0 : grid748a 64 = (173 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 65 = (29 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_65 : grid748Col 65 ≤ 3890189 / 1000000000 := by
  have h0 : grid748a 65 = (29 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 66 = (7 / 30 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_66 : grid748Col 66 ≤ 1926931 / 500000000 := by
  have h0 : grid748a 66 = (7 / 30 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 67 = (88 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_67 : grid748Col 67 ≤ 381793 / 100000000 := by
  have h0 : grid748a 67 = (88 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 68 = (59 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_68 : grid748Col 68 ≤ 59097 / 15625000 := by
  have h0 : grid748a 68 = (59 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 69 = (89 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_69 : grid748Col 69 ≤ 3746869 / 1000000000 := by
  have h0 : grid748a 69 = (89 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 70 = (179 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_70 : grid748Col 70 ≤ 3711729 / 1000000000 := by
  have h0 : grid748a 70 = (179 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 71 = (6 / 25 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_71 : grid748Col 71 ≤ 22981 / 6250000 := by
  have h0 : grid748a 71 = (6 / 25 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 72 = (181 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_72 : grid748Col 72 ≤ 1821189 / 500000000 := by
  have h0 : grid748a 72 = (181 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 73 = (91 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_73 : grid748Col 73 ≤ 902039 / 250000000 := by
  have h0 : grid748a 73 = (91 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 74 = (61 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_74 : grid748Col 74 ≤ 3574111 / 1000000000 := by
  have h0 : grid748a 74 = (61 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 75 = (92 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_75 : grid748Col 75 ≤ 55319 / 15625000 := by
  have h0 : grid748a 75 = (92 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 76 = (37 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_76 : grid748Col 76 ≤ 1753443 / 500000000 := by
  have h0 : grid748a 76 = (37 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 77 = (31 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_77 : grid748Col 77 ≤ 3473697 / 1000000000 := by
  have h0 : grid748a 77 = (31 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 78 = (187 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_78 : grid748Col 78 ≤ 3440663 / 1000000000 := by
  have h0 : grid748a 78 = (187 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 79 = (94 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_79 : grid748Col 79 ≤ 3407959 / 1000000000 := by
  have h0 : grid748a 79 = (94 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 80 = (63 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_80 : grid748Col 80 ≤ 3375401 / 1000000000 := by
  have h0 : grid748a 80 = (63 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 81 = (19 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_81 : grid748Col 81 ≤ 835791 / 250000000 := by
  have h0 : grid748a 81 = (19 / 75 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 82 = (191 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_82 : grid748Col 82 ≤ 413883 / 125000000 := by
  have h0 : grid748a 82 = (191 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 83 = (32 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_83 : grid748Col 83 ≤ 131171 / 40000000 := by
  have h0 : grid748a 83 = (32 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 84 = (193 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_84 : grid748Col 84 ≤ 649523 / 200000000 := by
  have h0 : grid748a 84 = (193 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 85 = (97 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_85 : grid748Col 85 ≤ 3216257 / 1000000000 := by
  have h0 : grid748a 85 = (97 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 86 = (13 / 50 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_86 : grid748Col 86 ≤ 3185019 / 1000000000 := by
  have h0 : grid748a 86 = (13 / 50 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 87 = (98 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_87 : grid748Col 87 ≤ 126163 / 40000000 := by
  have h0 : grid748a 87 = (98 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 88 = (197 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_88 : grid748Col 88 ≤ 3123243 / 1000000000 := by
  have h0 : grid748a 88 = (197 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 89 = (33 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_89 : grid748Col 89 ≤ 3092697 / 1000000000 := by
  have h0 : grid748a 89 = (33 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 90 = (199 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_90 : grid748Col 90 ≤ 1531127 / 500000000 := by
  have h0 : grid748a 90 = (199 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 91 = (4 / 15 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_91 : grid748Col 91 ≤ 303209 / 100000000 := by
  have h0 : grid748a 91 = (4 / 15 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 92 = (67 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_92 : grid748Col 92 ≤ 3002021 / 1000000000 := by
  have h0 : grid748a 92 = (67 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 93 = (101 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_93 : grid748Col 93 ≤ 2972223 / 1000000000 := by
  have h0 : grid748a 93 = (101 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 94 = (203 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_94 : grid748Col 94 ≤ 2942513 / 1000000000 := by
  have h0 : grid748a 94 = (203 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 95 = (34 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_95 : grid748Col 95 ≤ 2913067 / 1000000000 := by
  have h0 : grid748a 95 = (34 / 125 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 96 = (41 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_96 : grid748Col 96 ≤ 1441851 / 500000000 := by
  have h0 : grid748a 96 = (41 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 97 = (103 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_97 : grid748Col 97 ≤ 1427297 / 500000000 := by
  have h0 : grid748a 97 = (103 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 98 = (69 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_98 : grid748Col 98 ≤ 2825559 / 1000000000 := by
  have h0 : grid748a 98 = (69 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 99 = (104 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_99 : grid748Col 99 ≤ 1398387 / 500000000 := by
  have h0 : grid748a 99 = (104 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 100 = (209 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_100 : grid748Col 100 ≤ 346007 / 125000000 := by
  have h0 : grid748a 100 = (209 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 101 = (7 / 25 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_101 : grid748Col 101 ≤ 1369791 / 500000000 := by
  have h0 : grid748a 101 = (7 / 25 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 102 = (211 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_102 : grid748Col 102 ≤ 21181 / 7812500 := by
  have h0 : grid748a 102 = (211 / 750 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 103 = (106 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_103 : grid748Col 103 ≤ 2682991 / 1000000000 := by
  have h0 : grid748a 103 = (106 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 104 = (71 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_104 : grid748Col 104 ≤ 663717 / 250000000 := by
  have h0 : grid748a 104 = (71 / 250 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 105 = (107 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_105 : grid748Col 105 ≤ 82093 / 31250000 := by
  have h0 : grid748a 105 = (107 / 375 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 106 = (43 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col_106 : grid748Col 106 ≤ 162029 / 250000000 := by
  have h0 : grid748a 106 = (43 / 150 : ℝ) := by norm_num [grid748a, max_def, min_def]
  have h1 : grid748a 107 = (287 / 1000 : ℝ) := by norm_num [grid748a, max_def, min_def]
  simp only [grid748Col, grid748b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_0 : grid748Col2 0 ≤ 242811 / 125000000 := by
  have h0 : grid748a2 0 = (287 / 1000 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 1 = (36 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_1 : grid748Col2 1 ≤ 633337 / 250000000 := by
  have h0 : grid748a2 1 = (36 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 2 = (217 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_2 : grid748Col2 2 ≤ 2455029 / 1000000000 := by
  have h0 : grid748a2 2 = (217 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 3 = (109 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_3 : grid748Col2 3 ≤ 297143 / 125000000 := by
  have h0 : grid748a2 3 = (109 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 4 = (73 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_4 : grid748Col2 4 ≤ 1149751 / 500000000 := by
  have h0 : grid748a2 4 = (73 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 5 = (22 / 75 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_5 : grid748Col2 5 ≤ 34723 / 15625000 := by
  have h0 : grid748a2 5 = (22 / 75 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 6 = (221 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_6 : grid748Col2 6 ≤ 107263 / 50000000 := by
  have h0 : grid748a2 6 = (221 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 7 = (37 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_7 : grid748Col2 7 ≤ 2068639 / 1000000000 := by
  have h0 : grid748a2 7 = (37 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 8 = (223 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_8 : grid748Col2 8 ≤ 398443 / 200000000 := by
  have h0 : grid748a2 8 = (223 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 9 = (112 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_9 : grid748Col2 9 ≤ 958079 / 500000000 := by
  have h0 : grid748a2 9 = (112 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 10 = (3 / 10 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_10 : grid748Col2 10 ≤ 1840277 / 1000000000 := by
  have h0 : grid748a2 10 = (3 / 10 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 11 = (113 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_11 : grid748Col2 11 ≤ 882371 / 500000000 := by
  have h0 : grid748a2 11 = (113 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 12 = (227 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_12 : grid748Col2 12 ≤ 21117 / 12500000 := by
  have h0 : grid748a2 12 = (227 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 13 = (38 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_13 : grid748Col2 13 ≤ 1614303 / 1000000000 := by
  have h0 : grid748a2 13 = (38 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 14 = (229 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_14 : grid748Col2 14 ≤ 769689 / 500000000 := by
  have h0 : grid748a2 14 = (229 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 15 = (23 / 75 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_15 : grid748Col2 15 ≤ 732379 / 500000000 := by
  have h0 : grid748a2 15 = (23 / 75 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 16 = (77 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_16 : grid748Col2 16 ≤ 173781 / 125000000 := by
  have h0 : grid748a2 16 = (77 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 17 = (116 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_17 : grid748Col2 17 ≤ 658011 / 500000000 := by
  have h0 : grid748a2 17 = (116 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 18 = (233 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_18 : grid748Col2 18 ≤ 248377 / 200000000 := by
  have h0 : grid748a2 18 = (233 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 19 = (39 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_19 : grid748Col2 19 ≤ 1168011 / 1000000000 := by
  have h0 : grid748a2 19 = (39 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 20 = (47 / 150 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_20 : grid748Col2 20 ≤ 547103 / 500000000 := by
  have h0 : grid748a2 20 = (47 / 150 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 21 = (118 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_21 : grid748Col2 21 ≤ 255161 / 250000000 := by
  have h0 : grid748a2 21 = (118 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 22 = (79 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_22 : grid748Col2 22 ≤ 947129 / 1000000000 := by
  have h0 : grid748a2 22 = (79 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 23 = (119 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_23 : grid748Col2 23 ≤ 873837 / 1000000000 := by
  have h0 : grid748a2 23 = (119 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 24 = (239 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_24 : grid748Col2 24 ≤ 800571 / 1000000000 := by
  have h0 : grid748a2 24 = (239 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 25 = (8 / 25 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_25 : grid748Col2 25 ≤ 727509 / 1000000000 := by
  have h0 : grid748a2 25 = (8 / 25 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 26 = (241 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_26 : grid748Col2 26 ≤ 163613 / 250000000 := by
  have h0 : grid748a2 26 = (241 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 27 = (121 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_27 : grid748Col2 27 ≤ 290789 / 500000000 := by
  have h0 : grid748a2 27 = (121 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 28 = (81 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_28 : grid748Col2 28 ≤ 508689 / 1000000000 := by
  have h0 : grid748a2 28 = (81 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 29 = (122 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_29 : grid748Col2 29 ≤ 217981 / 500000000 := by
  have h0 : grid748a2 29 = (122 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 30 = (49 / 150 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_30 : grid748Col2 30 ≤ 363199 / 1000000000 := by
  have h0 : grid748a2 30 = (49 / 150 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 31 = (41 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_31 : grid748Col2 31 ≤ 290579 / 1000000000 := by
  have h0 : grid748a2 31 = (41 / 125 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 32 = (247 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_32 : grid748Col2 32 ≤ 108951 / 500000000 := by
  have h0 : grid748a2 32 = (247 / 750 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 33 = (124 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_33 : grid748Col2 33 ≤ 72673 / 500000000 := by
  have h0 : grid748a2 33 = (124 / 375 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 34 = (83 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_34 : grid748Col2 34 ≤ 72713 / 1000000000 := by
  have h0 : grid748a2 34 = (83 / 250 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 35 = (1 / 3 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_col2_35 : grid748Col2 35 ≤ 1 / 1000000000 := by
  have h0 : grid748a2 35 = (1 / 3 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  have h1 : grid748a2 36 = (100001 / 300000 : ℝ) := by norm_num [grid748a2, max_def, min_def]
  simp only [grid748Col2, grid748b2, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid748_blk1_0 : ∑ x ∈ range 25, grid748Col x ≤ 159842081 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [grid748_col_0, grid748_col_1, grid748_col_2, grid748_col_3, grid748_col_4, grid748_col_5, grid748_col_6, grid748_col_7, grid748_col_8, grid748_col_9, grid748_col_10, grid748_col_11, grid748_col_12, grid748_col_13, grid748_col_14, grid748_col_15, grid748_col_16, grid748_col_17, grid748_col_18, grid748_col_19, grid748_col_20, grid748_col_21, grid748_col_22, grid748_col_23, grid748_col_24]

theorem grid748_blk1_1 : ∑ x ∈ range 25, grid748Col (25 + x) ≤ 15856973 / 125000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid748_col_25, grid748_col_26, grid748_col_27, grid748_col_28, grid748_col_29, grid748_col_30, grid748_col_31, grid748_col_32, grid748_col_33, grid748_col_34, grid748_col_35, grid748_col_36, grid748_col_37, grid748_col_38, grid748_col_39, grid748_col_40, grid748_col_41, grid748_col_42, grid748_col_43, grid748_col_44, grid748_col_45, grid748_col_46, grid748_col_47, grid748_col_48, grid748_col_49]

theorem grid748_blk1_2 : ∑ x ∈ range 25, grid748Col (50 + x) ≤ 25059669 / 250000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid748_col_50, grid748_col_51, grid748_col_52, grid748_col_53, grid748_col_54, grid748_col_55, grid748_col_56, grid748_col_57, grid748_col_58, grid748_col_59, grid748_col_60, grid748_col_61, grid748_col_62, grid748_col_63, grid748_col_64, grid748_col_65, grid748_col_66, grid748_col_67, grid748_col_68, grid748_col_69, grid748_col_70, grid748_col_71, grid748_col_72, grid748_col_73, grid748_col_74]

theorem grid748_blk1_3 : ∑ x ∈ range 25, grid748Col (75 + x) ≤ 19745557 / 250000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid748_col_75, grid748_col_76, grid748_col_77, grid748_col_78, grid748_col_79, grid748_col_80, grid748_col_81, grid748_col_82, grid748_col_83, grid748_col_84, grid748_col_85, grid748_col_86, grid748_col_87, grid748_col_88, grid748_col_89, grid748_col_90, grid748_col_91, grid748_col_92, grid748_col_93, grid748_col_94, grid748_col_95, grid748_col_96, grid748_col_97, grid748_col_98, grid748_col_99]

theorem grid748_blk1_4 : ∑ x ∈ range 7, grid748Col (100 + x) ≤ 16831757 / 1000000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid748_col_100, grid748_col_101, grid748_col_102, grid748_col_103, grid748_col_104, grid748_col_105, grid748_col_106]

/-- **The `T₁` grid sum**: `0.4827506… ⩽ 2413753 / 5000000` (block sums joined with `Finset.sum_range_add`). -/
theorem gridSum748_zero_le :
    gridSumCol grid748a grid748b 107 grid748K ≤ 2413753 / 5000000 := by
  have h : gridSumCol grid748a grid748b 107 grid748K = ∑ i ∈ range 107, grid748Col i := rfl
  rw [h]
  have e1 : ∑ i ∈ range 50, grid748Col i = ∑ i ∈ range 25, grid748Col i + ∑ x ∈ range 25, grid748Col (25 + x) :=
    Finset.sum_range_add grid748Col 25 25
  have e2 : ∑ i ∈ range 75, grid748Col i = ∑ i ∈ range 50, grid748Col i + ∑ x ∈ range 25, grid748Col (50 + x) :=
    Finset.sum_range_add grid748Col 50 25
  have e3 : ∑ i ∈ range 100, grid748Col i = ∑ i ∈ range 75, grid748Col i + ∑ x ∈ range 25, grid748Col (75 + x) :=
    Finset.sum_range_add grid748Col 75 25
  have e4 : ∑ i ∈ range 107, grid748Col i = ∑ i ∈ range 100, grid748Col i + ∑ x ∈ range 7, grid748Col (100 + x) :=
    Finset.sum_range_add grid748Col 100 7
  linarith [grid748_blk1_0, grid748_blk1_1, grid748_blk1_2, grid748_blk1_3, grid748_blk1_4, e1, e2, e3, e4]

theorem grid748_blk2_0 : ∑ x ∈ range 25, grid748Col2 x ≤ 20858713 / 500000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [grid748_col2_0, grid748_col2_1, grid748_col2_2, grid748_col2_3, grid748_col2_4, grid748_col2_5, grid748_col2_6, grid748_col2_7, grid748_col2_8, grid748_col2_9, grid748_col2_10, grid748_col2_11, grid748_col2_12, grid748_col2_13, grid748_col2_14, grid748_col2_15, grid748_col2_16, grid748_col2_17, grid748_col2_18, grid748_col2_19, grid748_col2_20, grid748_col2_21, grid748_col2_22, grid748_col2_23, grid748_col2_24]

theorem grid748_blk2_1 : ∑ x ∈ range 11, grid748Col2 (25 + x) ≤ 399793 / 100000000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith [grid748_col2_25, grid748_col2_26, grid748_col2_27, grid748_col2_28, grid748_col2_29, grid748_col2_30, grid748_col2_31, grid748_col2_32, grid748_col2_33, grid748_col2_34, grid748_col2_35]

/-- **The `T₂` grid sum**: `0.0457154… ⩽ 228577 / 5000000` (block sums joined with `Finset.sum_range_add`). -/
theorem gridSum748_one_le :
    gridSumCol grid748a2 grid748b2 36 grid748K2 ≤ 228577 / 5000000 := by
  have h : gridSumCol grid748a2 grid748b2 36 grid748K2 = ∑ i ∈ range 36, grid748Col2 i := rfl
  rw [h]
  have e1 : ∑ i ∈ range 36, grid748Col2 i = ∑ i ∈ range 25, grid748Col2 i + ∑ x ∈ range 11, grid748Col2 (25 + x) :=
    Finset.sum_range_add grid748Col2 25 11
  linarith [grid748_blk2_0, grid748_blk2_1, e1]

/-! ### The covers -/

/-- **The `T₁` cover** at `(7 / 48, 287 / 1000)`: eventually every triple of `T₁` has `p₁` in a
column `i < 107` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover748_zero : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (7 / 48) (287 / 1000) 0 x,
    ∃ i ∈ range 107, ∃ k ∈ range (grid748K i),
      t.1 ∈ piece grid748a x i ∧ t.2.1 ∈ piece (grid748b i) x k := by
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
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid748a hp1 107
    (by rw [grid748a_zero]; exact hz1) (by rw [grid748a_last]; exact hy1)
  have hiN := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid748b i) hp2 (grid748K i)
    (by rw [grid748b_zero i]; exact hy2)
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := ChenCover5.four_mul_add_three_lt_of_tc5 hx1 h4 hai hcon (grid748_cap hiN)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover** at `(7 / 48, 287 / 1000)`: eventually every triple of `T₂` has `p₁` in a
column `i < 36` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover748_one : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (7 / 48) (287 / 1000) 1 x,
    ∃ i ∈ range 36, ∃ k ∈ range (grid748K2 i),
      t.1 ∈ piece grid748a2 x i ∧ t.2.1 ∈ piece (grid748b2 i) x k := by
  filter_upwards [ChenCover5.eventually_four_mul_add_three_lt_tc5, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid748a2 hp1 36
    (by rw [grid748a2_zero]; exact hy1)
    (by
      by_contra hcon
      rw [not_lt, grid748a2_last] at hcon
      have := ChenCover5.four_mul_add_three_lt_of_tc5 hx1 h4 hcon (hcon.trans h12') (by norm_num)
      linarith)
  have hiN := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid748b2 i) hp2 (grid748K2 i)
    (by rw [grid748b2_zero hiN]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := ChenCover5.four_mul_add_three_lt_of_tc5 hx1 h4 hai hcon (grid748_cap2 hiN)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bounds -/

/-- The grid densities at `(7 / 48, 287 / 1000)`: `D₀ = 2413753 / 5000000` for `T₁` and `D₁ = 228577 / 5000000` for `T₂`. -/
noncomputable def switchedDensity748 (j : Fin 2) : ℝ :=
  if j = 0 then 2413753 / 5000000 else 228577 / 5000000

theorem switchedDensity748_nonneg (j : Fin 2) : 0 ≤ switchedDensity748 j := by
  unfold switchedDensity748; split_ifs <;> norm_num

/-- **The `T₁` mass at `(7 / 48, 287 / 1000)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₀ ⩽ (D₀ + η)·2x/log x`. -/
theorem switchedMass748_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (7 / 48) (287 / 1000) 0 x : ℝ) ≤
      (switchedDensity748 0 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (7 / 48) (287 / 1000) 0 grid748a grid748b 107 grid748K
    (fun i _ => ⟨grid748a_pos i, grid748a_mono i⟩)
    (fun i _ k _ => ⟨grid748b_pos i k, grid748b_mono i k⟩)
    grid748_hab cover748_zero hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity748 0 = 2413753 / 5000000 := by simp [switchedDensity748]
  rw [e]
  linarith [gridSum748_zero_le]

/-- **The `T₂` mass at `(7 / 48, 287 / 1000)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₁ ⩽ (D₁ + η)·2x/log x`. -/
theorem switchedMass748_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (7 / 48) (287 / 1000) 1 x : ℝ) ≤
      (switchedDensity748 1 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (7 / 48) (287 / 1000) 1 grid748a2 grid748b2 36
    grid748K2 (fun i _ => ⟨grid748a2_pos i, grid748a2_mono i⟩)
    (fun i _ k _ => ⟨grid748b2_pos i k, grid748b2_mono i k⟩)
    grid748_hab2 cover748_one hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity748 1 = 228577 / 5000000 := by simp [switchedDensity748]
  rw [e]
  linarith [gridSum748_one_le]

theorem switchedMass748_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (7 / 48) (287 / 1000) j x : ℝ) ≤
      (switchedDensity748 j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass748_le_zero hSW hη
  · exact switchedMass748_le_one hSW hη

/-- `switchedMass748_le` with `siegelWalfisz_proved`. Unconditional. -/
theorem switchedMass748_le_proved (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (7 / 48) (287 / 1000) j x : ℝ) ≤
      (switchedDensity748 j + η) * (2 * x / Real.log x) :=
  switchedMass748_le siegelWalfisz_proved j hη

/-! ### The margin with the grid densities -/

/-- **The margin with grid densities at `(7 / 48, 287 / 1000)`**: the bracket exceeds twice the
switched part with `D₀`, `D₁` in place of `δ₁`, `δ₂` by at least `21 / 10000` (doubled units).
Unconditional; a constant comparison, not a count. -/
theorem chenMarginD748_ge :
    21 / 10000 + 2 * (6 * (7 / 48) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * switchedDensity748 0 + switchedDensity748 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (7 / 48)) -
        (∫ t in (7 / 48 : ℝ)..(287 / 1000),
          ChenMargin.sieveF0 ((499 / 1000 - t) / (7 / 48)) / t) := by
  have e0 : switchedDensity748 0 = 2413753 / 5000000 := by simp [switchedDensity748]
  have e1 : switchedDensity748 1 = 228577 / 5000000 := by simp [switchedDensity748]
  have hF : ChenMargin.sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact ChenMargin.sieveF0_of_le (by norm_num)
  rw [ChenMargin748.cm748_S2_eq, ChenMargin748.cm748_arg, hF, e0, e1]
  have h1 := ChenMargin748.cm748_sieveSmallF0_ge
  have h2 := ChenMargin748.cm748_log_S2_le
  have h2' : Real.log (86879 / 26500) / (2994 / 875) ≤ ((59368581 / 50000000 : ℝ) : ℝ) / (2994 / 875) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.SwitchedGrid748
