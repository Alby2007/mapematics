import PsiQ2.SophieGermain.LowerBound.SwitchedMassGen
import PsiQ2.SophieGermain.LowerBound.ChenMargin8
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# Brief 99, WS2: the density grids at `(1/8, 3/10)`, resolution `1/400`

**Conditional file** for the density bounds (`siegelWalfisz_obligation`, through
`SwitchedMassGen.switchedWGen_le_gridCol`); their `_proved` forms and the grid tables and
the margin are unconditional.

* **`T₁` (`j = 0`)**: columns `aᵢ = (50 + i)/400`, `i < 70`, covering
  `p₁ ∈ [x^{1/8}, x^{3/10})`; rows `bₖ = (120 + k)/400`, shared; column `i` has
  `(113 − i)/2` rows, enough by the cover condition `a + 2b ⩾ 201/200`. Grid sum
  `0.5784423…`, bounded by `D₀⁸ = 578443/1000000` (`gridSum8_zero_le`).
* **`T₂` (`j = 1`)**: columns `aᵢ = (120 + i)/400`, `i < 14`, covering
  `p₁ ∈ [x^{3/10}, x^{134/400})`; rows `(120 + i + k)/400`, **starting at the column's own
  `aᵢ`** (valid since `p₂ ⩾ p₁`), `(43 − 3i)/2` of them. Grid sum `0.0277629…`, bounded by
  `D₁⁸ = 27763/1000000` (`gridSum8_one_le`).

The column sums are certified as rationals by `norm_num`, one lemma per column; the values
were generated and checked exactly beforehand (`tools/chen_exponent/grid8_evidence.py` for
the scheme). The exact densities are `δ₁ = 0.548480…`, `δ₂ = 0.022666…` (notes §53.5).

`chenMarginD8_ge`: the bracket at `(1/8, 3/10)` exceeds twice the switched part computed
with `D₀⁸`, `D₁⁸` by at least `1/100` (doubled units; `1/200` in margin units). A constant
comparison, not a count.
-/

namespace PsiQ2.SwitchedGrid8

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen

/-! ### The `T₁` grid -/

/-- Columns `aᵢ = (50 + i)/400`. -/
noncomputable def grid8a (i : ℕ) : ℝ := (50 + (i : ℝ)) / 400

/-- Rows `bₖ = (120 + k)/400`, shared by the columns of the `T₁` grid. -/
noncomputable def grid8b (k : ℕ) : ℝ := (120 + (k : ℝ)) / 400

/-- Column `i` of the `T₁` grid has `(113 − i)/2` rows. -/
def grid8K (i : ℕ) : ℕ := (113 - i) / 2

/-- The column sums of the `T₁` grid. -/
noncomputable def grid8Col (i : ℕ) : ℝ := ∑ k ∈ range ((113 - i) / 2),
    (grid8a (i + 1) / grid8a i - 1) * (grid8b (k + 1) / grid8b k - 1) /
      (1 - grid8a (i + 1) - grid8b (k + 1))

theorem grid8_col_0 : grid8Col 0 ≤ 23903 / 1562500 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_1 : grid8Col 1 ≤ 15073459 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_2 : grid8Col 2 ≤ 3650333 / 250000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_3 : grid8Col 3 ≤ 14398493 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_4 : grid8Col 4 ≤ 6976739 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_5 : grid8Col 5 ≤ 13769787 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_6 : grid8Col 6 ≤ 13349059 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_7 : grid8Col 7 ≤ 3295599 / 250000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_8 : grid8Col 8 ≤ 798969 / 62500000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_9 : grid8Col 9 ≤ 6316021 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_10 : grid8Col 10 ≤ 245057 / 20000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_11 : grid8Col 11 ≤ 2423001 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_12 : grid8Col 12 ≤ 11753643 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_13 : grid8Col 13 ≤ 2325607 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_14 : grid8Col 14 ≤ 11282857 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_15 : grid8Col 15 ≤ 11168281 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_16 : grid8Col 16 ≤ 10837831 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_17 : grid8Col 17 ≤ 10733227 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_18 : grid8Col 18 ≤ 5208107 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_19 : grid8Col 19 ≤ 10320649 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_20 : grid8Col 20 ≤ 10015921 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_21 : grid8Col 21 ≤ 992857 / 100000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_22 : grid8Col 22 ≤ 9635097 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_23 : grid8Col 23 ≤ 382209 / 40000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_24 : grid8Col 24 ≤ 2318021 / 250000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_25 : grid8Col 25 ≤ 4599519 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_26 : grid8Col 26 ≤ 1785079 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_27 : grid8Col 27 ≤ 8858591 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_28 : grid8Col 28 ≤ 4296847 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_29 : grid8Col 29 ≤ 66661 / 7812500 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_30 : grid8Col 30 ≤ 129309 / 15625000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_31 : grid8Col 31 ≤ 256873 / 31250000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_32 : grid8Col 32 ≤ 1992637 / 250000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_33 : grid8Col 33 ≤ 7919531 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_34 : grid8Col 34 ≤ 3838511 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_35 : grid8Col 35 ≤ 3815221 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_36 : grid8Col 36 ≤ 1478859 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_37 : grid8Col 37 ≤ 1470361 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_38 : grid8Col 38 ≤ 3560773 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_39 : grid8Col 39 ≤ 708283 / 100000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_40 : grid8Col 40 ≤ 6858023 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_41 : grid8Col 41 ≤ 6822791 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_42 : grid8Col 42 ≤ 1320607 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_43 : grid8Col 43 ≤ 410689 / 62500000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_44 : grid8Col 44 ≤ 6355947 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_45 : grid8Col 45 ≤ 6326917 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_46 : grid8Col 46 ≤ 3058087 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_47 : grid8Col 47 ≤ 3044951 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_48 : grid8Col 48 ≤ 235327 / 40000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_49 : grid8Col 49 ≤ 5859459 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_50 : grid8Col 50 ≤ 113129 / 20000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_51 : grid8Col 51 ≤ 56351 / 10000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_52 : grid8Col 52 ≤ 5435531 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_53 : grid8Col 53 ≤ 2708187 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_54 : grid8Col 54 ≤ 1043997 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_55 : grid8Col 55 ≤ 5202861 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_56 : grid8Col 56 ≤ 9784 / 1953125 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_57 : grid8Col 57 ≤ 4994167 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_58 : grid8Col 58 ≤ 240171 / 50000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_59 : grid8Col 59 ≤ 4789923 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_60 : grid8Col 60 ≤ 2300833 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_61 : grid8Col 61 ≤ 573723 / 125000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_62 : grid8Col 62 ≤ 1100953 / 250000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_63 : grid8Col 63 ≤ 2196711 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_64 : grid8Col 64 ≤ 2104771 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_65 : grid8Col 65 ≤ 420053 / 100000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_66 : grid8Col 66 ≤ 2009279 / 500000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_67 : grid8Col 67 ≤ 4010817 / 1000000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_68 : grid8Col 68 ≤ 239411 / 62500000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

theorem grid8_col_69 : grid8Col 69 ≤ 764801 / 200000000 := by
  simp only [grid8Col, grid8a, grid8b]
  norm_num [Finset.sum_range_succ]

/-- **The `T₁` grid sum**: `0.5784423… ⩽ D₀⁸ = 578443/1000000`. -/
theorem gridSum8_zero_le :
    gridSumCol grid8a (fun _ => grid8b) 70 grid8K ≤ 578443 / 1000000 := by
  have h : gridSumCol grid8a (fun _ => grid8b) 70 grid8K = ∑ i ∈ range 70, grid8Col i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [grid8_col_0, grid8_col_1, grid8_col_2, grid8_col_3, grid8_col_4, grid8_col_5, grid8_col_6, grid8_col_7, grid8_col_8, grid8_col_9, grid8_col_10, grid8_col_11, grid8_col_12, grid8_col_13, grid8_col_14, grid8_col_15, grid8_col_16, grid8_col_17, grid8_col_18, grid8_col_19, grid8_col_20, grid8_col_21, grid8_col_22, grid8_col_23, grid8_col_24, grid8_col_25, grid8_col_26, grid8_col_27, grid8_col_28, grid8_col_29, grid8_col_30, grid8_col_31, grid8_col_32, grid8_col_33, grid8_col_34, grid8_col_35, grid8_col_36, grid8_col_37, grid8_col_38, grid8_col_39, grid8_col_40, grid8_col_41, grid8_col_42, grid8_col_43, grid8_col_44, grid8_col_45, grid8_col_46, grid8_col_47, grid8_col_48, grid8_col_49, grid8_col_50, grid8_col_51, grid8_col_52, grid8_col_53, grid8_col_54, grid8_col_55, grid8_col_56, grid8_col_57, grid8_col_58, grid8_col_59, grid8_col_60, grid8_col_61, grid8_col_62, grid8_col_63, grid8_col_64, grid8_col_65, grid8_col_66, grid8_col_67, grid8_col_68, grid8_col_69]

/-! ### The `T₂` grid, rows per column -/

/-- Columns `aᵢ = (120 + i)/400`. -/
noncomputable def grid8a2 (i : ℕ) : ℝ := (120 + (i : ℝ)) / 400

/-- Rows of column `i`: `(120 + i + k)/400`, starting at the column's own `aᵢ`. -/
noncomputable def grid8b2 (i k : ℕ) : ℝ := (120 + (i : ℝ) + (k : ℝ)) / 400

/-- Column `i` of the `T₂` grid has `(43 − 3i)/2` rows. -/
def grid8K2 (i : ℕ) : ℕ := (43 - 3 * i) / 2

/-- The column sums of the `T₂` grid. -/
noncomputable def grid8Col2 (i : ℕ) : ℝ := ∑ k ∈ range ((43 - 3 * i) / 2),
    (grid8a2 (i + 1) / grid8a2 i - 1) * (grid8b2 i (k + 1) / grid8b2 i k - 1) /
      (1 - grid8a2 (i + 1) - grid8b2 i (k + 1))

theorem grid8_col2_0 : grid8Col2 0 ≤ 364533 / 100000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_1 : grid8Col2 1 ≤ 1732183 / 500000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_2 : grid8Col2 2 ≤ 15563 / 5000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_3 : grid8Col2 3 ≤ 1467231 / 500000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_4 : grid8Col2 4 ≤ 1292793 / 500000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_5 : grid8Col2 5 ≤ 2409781 / 1000000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_6 : grid8Col2 6 ≤ 2063243 / 1000000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_7 : grid8Col2 7 ≤ 1889287 / 1000000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_8 : grid8Col2 8 ≤ 1544539 / 1000000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_9 : grid8Col2 9 ≤ 1371949 / 1000000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_10 : grid8Col2 10 ≤ 1028451 / 1000000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_11 : grid8Col2 11 ≤ 107093 / 125000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_12 : grid8Col2 12 ≤ 10279 / 20000000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

theorem grid8_col2_13 : grid8Col2 13 ≤ 4283 / 12500000 := by
  simp only [grid8Col2, grid8a2, grid8b2]
  norm_num [Finset.sum_range_succ]

/-- **The `T₂` grid sum**: `0.0277629… ⩽ D₁⁸ = 27763/1000000`. -/
theorem gridSum8_one_le : gridSumCol grid8a2 grid8b2 14 grid8K2 ≤ 27763 / 1000000 := by
  have h : gridSumCol grid8a2 grid8b2 14 grid8K2 = ∑ i ∈ range 14, grid8Col2 i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [grid8_col2_0, grid8_col2_1, grid8_col2_2, grid8_col2_3, grid8_col2_4, grid8_col2_5, grid8_col2_6, grid8_col2_7, grid8_col2_8, grid8_col2_9, grid8_col2_10, grid8_col2_11, grid8_col2_12, grid8_col2_13]

/-! ### The covers -/

/-- **The `T₁` cover** at `(1/8, 3/10)`: eventually every triple of `T₁` has `p₁` in a
column `i < 70` and `p₂` in a row `k < (113 − i)/2`. -/
theorem cover8_zero : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (1 / 8) (3 / 10) 0 x,
    ∃ i ∈ range 70, ∃ k ∈ range (grid8K i), t.1 ∈ piece grid8a x i ∧ t.2.1 ∈ piece grid8b x k := by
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
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid8a hp1 70
    (by convert hz1 using 2; norm_num [grid8a])
    (by convert hy1 using 2; norm_num [grid8a])
  have hi70 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece grid8b hp2 (grid8K i)
    (by convert hy2 using 2; norm_num [grid8b])
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have hKi : (112 : ℝ) ≤ 2 * (grid8K i : ℝ) + i := by
        have : 112 ≤ 2 * grid8K i + i := by unfold grid8K; omega
        exact_mod_cast this
      have := four_mul_add_three_lt_of hx1 h4 hai hcon
        (by simp only [grid8a, grid8b]; linarith)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-- **The `T₂` cover** at `(1/8, 3/10)`: eventually every triple of `T₂` has `p₁` in a
column `i < 14` and `p₂` in a row `k < (43 − 3i)/2` of that column. -/
theorem cover8_one : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (1 / 8) (3 / 10) 1 x,
    ∃ i ∈ range 14, ∃ k ∈ range (grid8K2 i),
      t.1 ∈ piece grid8a2 x i ∧ t.2.1 ∈ piece (grid8b2 i) x k := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid8a2 hp1 14
    (by convert hy1 using 2; norm_num [grid8a2])
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := four_mul_add_three_lt_of hx1 h4 hcon (hcon.trans h12')
        (by simp only [grid8a2]; norm_num)
      linarith)
  have hi14 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid8b2 i) hp2 (grid8K2 i)
    (by
      have e : grid8b2 i 0 = grid8a2 i := by simp [grid8b2, grid8a2]
      rw [e]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have hKi : (42 : ℝ) ≤ 2 * (grid8K2 i : ℝ) + 3 * i := by
        have : 42 ≤ 2 * grid8K2 i + 3 * i := by unfold grid8K2; omega
        exact_mod_cast this
      have := four_mul_add_three_lt_of hx1 h4 hai hcon
        (by simp only [grid8a2, grid8b2]; linarith)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bounds -/

/-- The grid densities at `(1/8, 3/10)`: `D₀⁸ = 578443/1000000` for `T₁` and
`D₁⁸ = 27763/1000000` for `T₂`. -/
noncomputable def switchedDensity8 (j : Fin 2) : ℝ :=
  if j = 0 then 578443 / 1000000 else 27763 / 1000000

/-- **The `T₁` mass at `(1/8, 3/10)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₀ ⩽ (D₀⁸ + η)·2x/log x`. -/
theorem switchedMass8_le_zero (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (3 / 10) 0 x : ℝ) ≤
      (switchedDensity8 0 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (1 / 8) (3 / 10) 0 grid8a (fun _ => grid8b) 70 grid8K
    (fun i _ => ⟨by unfold grid8a; positivity, by unfold grid8a; push_cast; linarith⟩)
    (fun i _ k _ => ⟨by unfold grid8b; positivity, by unfold grid8b; push_cast; linarith⟩)
    (fun i hi k hk => by
      have hi' := Finset.mem_range.mp hi
      have hk' := Finset.mem_range.mp hk
      have : i + k ≤ 108 := by unfold grid8K at hk'; omega
      have : (i : ℝ) + k ≤ 108 := by exact_mod_cast this
      simp only [grid8a, grid8b]; push_cast; linarith)
    cover8_zero hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity8 0 = 578443 / 1000000 := by simp [switchedDensity8]
  rw [e]
  linarith [gridSum8_zero_le]

/-- **The `T₂` mass at `(1/8, 3/10)`**, conditional on `siegelWalfisz_obligation`:
eventually `W₁ ⩽ (D₁⁸ + η)·2x/log x`. -/
theorem switchedMass8_le_one (hSW : siegelWalfisz_obligation) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (3 / 10) 1 x : ℝ) ≤
      (switchedDensity8 1 + η) * (2 * x / Real.log x) := by
  have h := switchedWGen_le_gridCol hSW (1 / 8) (3 / 10) 1 grid8a2 grid8b2 14 grid8K2
    (fun i _ => ⟨by unfold grid8a2; positivity, by unfold grid8a2; push_cast; linarith⟩)
    (fun i _ k _ => ⟨by unfold grid8b2; positivity, by unfold grid8b2; push_cast; linarith⟩)
    (fun i hi k hk => by
      have hi' := Finset.mem_range.mp hi
      have hk' := Finset.mem_range.mp hk
      have : 2 * i + k ≤ 38 := by unfold grid8K2 at hk'; omega
      have : 2 * (i : ℝ) + k ≤ 38 := by exact_mod_cast this
      simp only [grid8a2, grid8b2]; push_cast; linarith)
    cover8_one hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity8 1 = 27763 / 1000000 := by simp [switchedDensity8]
  rw [e]
  linarith [gridSum8_one_le]

/-- **The switched masses at `(1/8, 3/10)`**, both `j`, conditional on
`siegelWalfisz_obligation`. -/
theorem switchedMass8_le (hSW : siegelWalfisz_obligation) (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (3 / 10) j x : ℝ) ≤
      (switchedDensity8 j + η) * (2 * x / Real.log x) := by
  fin_cases j
  · exact switchedMass8_le_zero hSW hη
  · exact switchedMass8_le_one hSW hη

/-- `switchedMass8_le` with `siegelWalfisz_proved`. Unconditional. -/
theorem switchedMass8_le_proved (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedWGen (1 / 8) (3 / 10) j x : ℝ) ≤
      (switchedDensity8 j + η) * (2 * x / Real.log x) :=
  switchedMass8_le siegelWalfisz_proved j hη

/-! ### The margin with the grid densities -/

/-- **The margin with grid densities at `(1/8, 3/10)`**: the bracket of
`chenMainSmall8_combined` exceeds twice the switched part with `D₀⁸`, `D₁⁸` in place of
`δ₁`, `δ₂` by at least `1/100` (doubled units; `1/200` in the units of `chenMarginGen`).
Unconditional; a constant comparison, not a count. The interval value of the excess is
`≈ 0.0129`. -/
theorem chenMarginD8_ge :
    1 / 100 + 2 * (6 * (1 / 8) * ChenMargin.sieveF0 (6 * (499 / 1000)) *
        (1 / 2 * switchedDensity8 0 + switchedDensity8 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / (1 / 8)) -
        (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) := by
  have e0 : switchedDensity8 0 = 578443 / 1000000 := by simp [switchedDensity8]
  have e1 : switchedDensity8 1 = 27763 / 1000000 := by simp [switchedDensity8]
  have hF : ChenMargin.sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    exact ChenMargin.sieveF0_of_le (by norm_num)
  have hfun : (fun t : ℝ => ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) =
      ChenMargin8.chen8G := by
    funext t
    simp only [ChenMargin8.chen8G]
    congr 3
    norm_num
  have hS2 : (∫ t in (1 / 8 : ℝ)..(3 / 10), ChenMargin.sieveF0 ((499 / 1000 - t) / (1 / 8)) / t) =
      Real.log (4488 / 995) / (499 / 125) := by
    rw [hfun]; exact ChenMargin8.chen8G_integral_eq
  rw [show (499 / 1000 : ℝ) / (1 / 8) = 499 / 125 by norm_num, hS2, hF, e0, e1]
  have h1 := ChenMargin8.sieveSmallF0_eight_ge
  have h2 := ChenMargin8.log_S2_le
  have h2' : Real.log (4488 / 995) / (499 / 125) ≤ (37660493 / 25000000 : ℝ) / (499 / 125) :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  norm_num at h1 h2' ⊢
  linarith

end PsiQ2.SwitchedGrid8
