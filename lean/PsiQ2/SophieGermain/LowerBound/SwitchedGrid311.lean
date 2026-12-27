import PsiQ2.SophieGermain.LowerBound.ChenAssemblyL

/-!
# Brief 110, WS1: the `j = 1` density grid at `(α, β) = (3/11, 3/11)`, resolution `1/400`

New file; no frozen declaration is edited. At `(α, β) = (3/11, 3/11)` only the `j = 1` switched
mass `W₁` matters (`T₀ = 0` on the diagonal, Brief 109). The triples of `T₂` have
`x^{3/11} ⩽ p₁ ⩽ p₂` and `p₁p₂² ⩽ 4x + 3`. With the frozen cover threshold `201/200`
(`SwitchedMass.four_mul_add_three_lt_of`; `tools/chen_exponent/frontier.py`'s default `Tc`) this
gives `p₁ < x^{201/600}` and, for `p₁ ⩾ x^{a}`, `p₂ < x^{(201/200 − a)/2}`.

* **columns** `aᵢ = max(3/11, (109 + i)/400)`, `i < 25`, covering `p₁ ∈ [x^{3/11}, x^{201/600})`
  (`a₀ = 3/11`, `a₂₅ = 201/600 = 134/400`);
* **rows** of column `i`: `min(max(aᵢ, (109 + i + k)/400), (201/200 − aᵢ)/2)`, `k ⩽ Kᵢ`,
  `Kᵢ = (76 − 3i)/2`, starting at the column's own `aᵢ` (`p₂ ⩾ p₁`), the last row ending
  exactly at `(201/200 − aᵢ)/2`;
* 25 columns and 494 cells, as `frontier.py` (`grid_size`: `(25, 494)`); the exact grid sum is
  `0.0848328879…`, reproduced exactly by an independent computation with the formulas above
  (`tools/chen_exponent/run_grid311.py`); the Lean bound is `D₁³¹¹ = 8484/100000`.

Every box has `a_{i+1} + b_{i,k+1} ⩽ 0.67125 ⩽ 7/10`. The column bounds are proved one `norm_num`
lemma per column. The grid sum and the cover are unconditional; the density bound for `W₁`
(WS2) is conditional on `siegelWalfisz_obligation` and has a `_proved` form. Nothing here
concerns `H` and no count is claimed.
-/

namespace PsiQ2.SwitchedGrid311

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.SwitchedMassGen PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen

/-- Columns `aᵢ = max(3/11, (109 + i)/400)`. -/
noncomputable def grid311a (i : ℕ) : ℝ := max (3 / 11) ((109 + (i : ℝ)) / 400)

/-- Rows of column `i`: `min(max(aᵢ, (109 + i + k)/400), (201/200 − aᵢ)/2)`. -/
noncomputable def grid311b (i k : ℕ) : ℝ :=
  min (max (grid311a i) ((109 + (i : ℝ) + (k : ℝ)) / 400)) ((201 / 200 - grid311a i) / 2)

/-- Column `i` has `(76 − 3i)/2` rows. -/
def grid311K (i : ℕ) : ℕ := (76 - 3 * i) / 2

/-- The column sums. -/
noncomputable def grid311Col (i : ℕ) : ℝ := ∑ k ∈ range ((76 - 3 * i) / 2),
    (grid311a (i + 1) / grid311a i - 1) * (grid311b i (k + 1) / grid311b i k - 1) /
      (1 - grid311a (i + 1) - grid311b i (k + 1))

theorem grid311a_zero : grid311a 0 = 3 / 11 := by norm_num [grid311a, max_def]

theorem grid311a_last : grid311a 25 = 201 / 600 := by norm_num [grid311a, max_def]

theorem grid311a_ge (i : ℕ) : (109 + (i : ℝ)) / 400 ≤ grid311a i := le_max_right _ _

theorem grid311a_le {i : ℕ} (hi : i < 25) : grid311a i ≤ 201 / 600 := by
  have : (i : ℝ) ≤ 24 := by exact_mod_cast (by omega : i ≤ 24)
  exact max_le (by norm_num) (by linarith)

theorem grid311a_pos (i : ℕ) : 0 < grid311a i :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem grid311a_mono (i : ℕ) : grid311a i ≤ grid311a (i + 1) := by
  unfold grid311a; push_cast; exact max_le_max le_rfl (by linarith)

theorem grid311a_succ_le (i : ℕ) : grid311a (i + 1) ≤ grid311a i + 1 / 400 := by
  unfold grid311a; push_cast
  exact max_le (by linarith [le_max_left (3 / 11 : ℝ) ((109 + (i : ℝ)) / 400)])
    (by linarith [le_max_right (3 / 11 : ℝ) ((109 + (i : ℝ)) / 400)])

theorem grid311b_le_cap (i k : ℕ) : grid311b i k ≤ (201 / 200 - grid311a i) / 2 :=
  min_le_right _ _

theorem grid311b_pos {i : ℕ} (hi : i < 25) (k : ℕ) : 0 < grid311b i k :=
  lt_min (lt_of_lt_of_le (grid311a_pos i) (le_max_left _ _))
    (by linarith [grid311a_le hi])

theorem grid311b_mono (i k : ℕ) : grid311b i k ≤ grid311b i (k + 1) := by
  unfold grid311b; push_cast; exact min_le_min (max_le_max le_rfl (by linarith)) le_rfl

theorem grid311b_zero {i : ℕ} (hi : i < 25) : grid311b i 0 = grid311a i := by
  unfold grid311b
  rw [Nat.cast_zero, add_zero, max_eq_left (grid311a_ge i),
    min_eq_left (by linarith [grid311a_le hi])]

/-- The last row of column `i` reaches the cover bound. -/
theorem grid311_cap {i : ℕ} (hi : i < 25) :
    201 / 200 ≤ grid311a i + 2 * grid311b i (grid311K i) := by
  have hK : (75 : ℝ) ≤ 2 * (grid311K i : ℝ) + 3 * i := by
    have : 75 ≤ 2 * grid311K i + 3 * i := by unfold grid311K; omega
    exact_mod_cast this
  have ha := grid311a_ge i
  have hm := le_max_right (grid311a i) ((109 + (i : ℝ) + (grid311K i : ℝ)) / 400)
  unfold grid311b
  rcases min_cases (max (grid311a i) ((109 + (i : ℝ) + (grid311K i : ℝ)) / 400))
      ((201 / 200 - grid311a i) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Every box has `a_{i+1} + b_{i,k+1} ⩽ 7/10` (the largest is `0.67125`). -/
theorem grid311_hab : ∀ i ∈ range 25, ∀ k ∈ range (grid311K i),
    grid311a (i + 1) + grid311b i (k + 1) ≤ 7 / 10 := by
  intro i hi k _
  have hi' := Finset.mem_range.mp hi
  linarith [grid311a_succ_le i, grid311b_le_cap i (k + 1), grid311a_le hi']

/-! ### The column sums -/

theorem grid311_col_0 : grid311Col 0 ≤ 3043467 / 500000000 := by
  have h0 : grid311a 0 = (3 / 11 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 1 = (11 / 40 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_1 : grid311Col 1 ≤ 6433029 / 1000000000 := by
  have h0 : grid311a 1 = (11 / 40 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 2 = (111 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_2 : grid311Col 2 ≤ 614227 / 100000000 := by
  have h0 : grid311a 2 = (111 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 3 = (7 / 25 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_3 : grid311Col 3 ≤ 5855119 / 1000000000 := by
  have h0 : grid311a 3 = (7 / 25 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 4 = (113 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_4 : grid311Col 4 ≤ 5570203 / 1000000000 := by
  have h0 : grid311a 4 = (113 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 5 = (57 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_5 : grid311Col 5 ≤ 2644293 / 500000000 := by
  have h0 : grid311a 5 = (57 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 6 = (23 / 80 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_6 : grid311Col 6 ≤ 2504449 / 500000000 := by
  have h0 : grid311a 6 = (23 / 80 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 7 = (29 / 100 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_7 : grid311Col 7 ≤ 946443 / 200000000 := by
  have h0 : grid311a 7 = (29 / 100 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 8 = (117 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_8 : grid311Col 8 ≤ 2228583 / 500000000 := by
  have h0 : grid311a 8 = (117 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 9 = (59 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_9 : grid311Col 9 ≤ 4184837 / 1000000000 := by
  have h0 : grid311a 9 = (59 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 10 = (119 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_10 : grid311Col 10 ≤ 195693 / 50000000 := by
  have h0 : grid311a 10 = (119 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 11 = (3 / 10 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_11 : grid311Col 11 ≤ 364533 / 100000000 := by
  have h0 : grid311a 11 = (3 / 10 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 12 = (121 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_12 : grid311Col 12 ≤ 27023 / 8000000 := by
  have h0 : grid311a 12 = (121 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 13 = (61 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_13 : grid311Col 13 ≤ 15563 / 5000000 := by
  have h0 : grid311a 13 = (61 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 14 = (123 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_14 : grid311Col 14 ≤ 2848133 / 1000000000 := by
  have h0 : grid311a 14 = (123 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 15 = (31 / 100 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_15 : grid311Col 15 ≤ 1292793 / 500000000 := by
  have h0 : grid311a 15 = (31 / 100 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 16 = (5 / 16 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_16 : grid311Col 16 ≤ 1161791 / 500000000 := by
  have h0 : grid311a 16 = (5 / 16 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 17 = (63 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_17 : grid311Col 17 ≤ 2063243 / 1000000000 := by
  have h0 : grid311a 17 = (63 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 18 = (127 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_18 : grid311Col 18 ≤ 360637 / 200000000 := by
  have h0 : grid311a 18 = (127 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 19 = (8 / 25 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_19 : grid311Col 19 ≤ 1544539 / 1000000000 := by
  have h0 : grid311a 19 = (8 / 25 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 20 = (129 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_20 : grid311Col 20 ≤ 257183 / 200000000 := by
  have h0 : grid311a 20 = (129 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 21 = (13 / 40 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_21 : grid311Col 21 ≤ 1028451 / 1000000000 := by
  have h0 : grid311a 21 = (13 / 40 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 22 = (131 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_22 : grid311Col 22 ≤ 770747 / 1000000000 := by
  have h0 : grid311a 22 = (131 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 23 = (33 / 100 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_23 : grid311Col 23 ≤ 10279 / 20000000 := by
  have h0 : grid311a 23 = (33 / 100 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 24 = (133 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

theorem grid311_col_24 : grid311Col 24 ≤ 5133 / 20000000 := by
  have h0 : grid311a 24 = (133 / 400 : ℝ) := by norm_num [grid311a, max_def, min_def]
  have h1 : grid311a 25 = (67 / 200 : ℝ) := by norm_num [grid311a, max_def, min_def]
  simp only [grid311Col, grid311b, h0, h1]
  norm_num [Finset.sum_range_succ, min_def, max_def]

/-- **The grid sum**: `0.0848328879… ⩽ D₁³¹¹ = 8484/100000`. -/
theorem gridSum311_le :
    gridSumCol grid311a grid311b 25 grid311K ≤ 8484 / 100000 := by
  have h : gridSumCol grid311a grid311b 25 grid311K = ∑ i ∈ range 25, grid311Col i := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith [grid311_col_0, grid311_col_1, grid311_col_2, grid311_col_3, grid311_col_4, grid311_col_5, grid311_col_6, grid311_col_7, grid311_col_8, grid311_col_9, grid311_col_10, grid311_col_11, grid311_col_12, grid311_col_13, grid311_col_14, grid311_col_15, grid311_col_16, grid311_col_17, grid311_col_18, grid311_col_19, grid311_col_20, grid311_col_21, grid311_col_22, grid311_col_23, grid311_col_24]

/-! ### The cover -/

/-- **The cover** at `(3/11, 3/11)`: eventually every triple of `T₂` has `p₁` in a column
`i < 25` and `p₂` in a row `k < Kᵢ` of that column. -/
theorem cover311 : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen (3 / 11) (3 / 11) 1 x,
    ∃ i ∈ range 25, ∃ k ∈ range (grid311K i),
      t.1 ∈ piece grid311a x i ∧ t.2.1 ∈ piece (grid311b i) x k := by
  filter_upwards [eventually_four_mul_add_three_lt, eventually_ge_atTop 1] with x h4 hx1
  rintro ⟨p₁, p₂, p₃⟩ ht
  obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hp1, hp2, -, -, hy1, h12, hN, -⟩ := mem_switchedTriplesGen_one.mp htm
  rw [le_yGen_iff] at hy1
  have hN' : (p₁ : ℝ) * p₂ ^ 2 ≤ 4 * x + 3 := by
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [NS] at this; exact this
  have h12' : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast h12
  obtain ⟨i, hi, hpi⟩ := exists_mem_piece grid311a hp1 25
    (by rw [grid311a_zero]; exact hy1)
    (by
      by_contra hcon
      rw [not_lt, grid311a_last] at hcon
      have := four_mul_add_three_lt_of hx1 h4 hcon (hcon.trans h12') (by norm_num)
      linarith)
  have hi25 := Finset.mem_range.mp hi
  have hai := (mem_primesRange.mp hpi).2.1
  obtain ⟨k, hk, hpk⟩ := exists_mem_piece (grid311b i) hp2 (grid311K i)
    (by rw [grid311b_zero hi25]; exact hai.trans h12')
    (by
      by_contra hcon
      rw [not_lt] at hcon
      have := four_mul_add_three_lt_of hx1 h4 hai hcon (grid311_cap hi25)
      linarith)
  exact ⟨i, hi, k, hk, hpi, hpk⟩

/-! ### The density bound (WS2) -/

/-- The grid density at `(3/11, 3/11)` for `T₂`: `D₁³¹¹ = 8484/100000`. -/
noncomputable def switchedDensity311 : ℝ := 8484 / 100000

theorem switchedDensity311_nonneg : 0 ≤ switchedDensity311 := by
  unfold switchedDensity311; norm_num

/-- **The `T₂` mass at `(3/11, 3/11)`**, conditional on `siegelWalfisz_obligation`: for every
`η > 0`, eventually `W₁ ⩽ (D₁³¹¹ + η)·2x/log x`. `switchedWGen_le_gridCol` at `(3/11, 3/11)`,
`j = 1`, with the grid of this file; its side conditions are discharged explicitly: `0 < aᵢ ⩽
aᵢ₊₁` (`grid311a_pos`, `grid311a_mono`), `0 < bᵢₖ ⩽ bᵢ,ₖ₊₁` (`grid311b_pos`, `grid311b_mono`),
`aᵢ₊₁ + bᵢ,ₖ₊₁ ⩽ 7/10` (`grid311_hab`), and the cover (`cover311`). -/
theorem switchedMass311_le (hSW : siegelWalfisz_obligation) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, (switchedWGen (3 / 11) (3 / 11) 1 x : ℝ) ≤
      (switchedDensity311 + η) * (2 * x / Real.log x) := by
  intro η hη
  have h := switchedWGen_le_gridCol hSW (3 / 11) (3 / 11) 1 grid311a grid311b 25 grid311K
    (fun i _ => ⟨grid311a_pos i, grid311a_mono i⟩)
    (fun i hi k _ => ⟨grid311b_pos (Finset.mem_range.mp hi) k, grid311b_mono i k⟩)
    grid311_hab cover311 hη
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := div_nonneg (by positivity) (Real.log_pos hx1).le
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ h2x)
  have e : switchedDensity311 = 8484 / 100000 := rfl
  rw [e]
  linarith [gridSum311_le]

/-- `switchedMass311_le` with `siegelWalfisz_proved`. Unconditional, no premises. -/
theorem switchedMass311_le_proved :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, (switchedWGen (3 / 11) (3 / 11) 1 x : ℝ) ≤
      (switchedDensity311 + η) * (2 * x / Real.log x) :=
  switchedMass311_le siegelWalfisz_proved

end PsiQ2.SwitchedGrid311
