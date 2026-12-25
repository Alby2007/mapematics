import PsiQ2.SophieGermain.LowerBound.SwitchedDistributionGen
import PsiQ2.SophieGermain.LowerBound.SwitchedMass

/-!
# Brief 99, WS2: the switched density by per-column grids, for general exponents

**Conditional file**: the grid theorem assumes `siegelWalfisz_obligation`, used only
through `SwitchedMass.fiber_le_box` (primes in short intervals). Its `_proved` forms
discharge it with `siegelWalfisz_proved`.

Brief 75's grid theorem (`SwitchedMass.switchedW_le_grid`) covers the pairs `(p₁, p₂)` of
`T_j` by boxes whose rows are shared by every column. At `α = 1/8` the `T₂` range has
fourteen columns at resolution `1/400`, and shared rows starting at `x^{3/10}` count the
pairs with `p₂ < p₁` as well; the resulting bound is too large for Chen's margin
(notes §53.5). This file:
* defines the general triple set `tripleSetGen` and proves the box bound for it;
* proves the **per-column grid theorem** `switchedWGen_le_gridCol`, where column `i` has its
  own rows `b i k`, and derives the shape of `switchedW_le_grid` from it
  (`switchedW_le_grid_of_gridCol`, the case `b i = b`);
* gives the two grids at `(1/8, 3/10)`, resolution `1/400`, with their covers and their
  sums as rationals: the `T₁` grid (70 columns, rows shared) and the `T₂` grid
  (14 columns, rows starting at each column's own `aᵢ`);
* proves the margin with these grid densities, `chenMarginD8_ge`.

No frozen file is edited; `fiber_le_box`, `sum_piece_le`, `piece`, `exists_mem_piece` and
`four_mul_add_three_lt_of` are reused from `SwitchedMass.lean` unchanged.
-/

namespace PsiQ2.SwitchedMassGen

open Finset Filter Real PsiQ2.SwitchedDistribution PsiQ2.SwitchedDistributionGen
  PsiQ2.SwitchedMass PsiQ2.MertensPowerRange PsiQ2.ChenParamsGen

/-! ### The triple set and its boxes -/

/-- The triples of `T_j` at `(α, β)` with product in `[2x + 3, 4x + 3)`. -/
noncomputable def tripleSetGen (α β : ℝ) (j : Fin 2) (x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (switchedValues x).biUnion (switchedTriplesGen α β j x)

theorem tripleSetGen_frozen : tripleSetGen (1 / 10) (997 / 3000) = tripleSet := rfl

theorem prod_eq_of_memGen {α β : ℝ} {j : Fin 2} {x m : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ switchedTriplesGen α β j x m) : t.1 * t.2.1 * t.2.2 = m ∧ t.2.2.Prime := by
  obtain ⟨p₁, p₂, p₃⟩ := t
  fin_cases j
  · obtain ⟨-, -, h3, h4, -⟩ := mem_switchedTriplesGen_zero.mp ht; exact ⟨h4, h3⟩
  · obtain ⟨-, -, h3, h4, -⟩ := mem_switchedTriplesGen_one.mp ht; exact ⟨h4, h3⟩

theorem switchedWGen_eq_card (α β : ℝ) (j : Fin 2) (x : ℕ) :
    switchedWGen α β j x = (tripleSetGen α β j x).card := by
  unfold switchedWGen tripleSetGen switchedAGen
  rw [card_biUnion]
  intro m _ m' _ hmm'
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t ht ht'
  exact hmm' ((prod_eq_of_memGen ht).1.symm.trans (prod_eq_of_memGen ht').1)

theorem mem_fiberGen {α β : ℝ} {j : Fin 2} {x : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ tripleSetGen α β j x) (hq : 0 < t.1 * t.2.1) :
    t.2.2 ∈ fiberPrimes x (t.1 * t.2.1) := by
  obtain ⟨m, hm, htm⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hprod, hp3⟩ := prod_eq_of_memGen htm
  rw [switchedValues, Finset.mem_Ico] at hm
  rw [fiberPrimes, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, hp3⟩
  · rw [Nat.div_lt_iff_lt_mul hq]; rw [mul_comm] at hprod; nlinarith
  · rw [Nat.le_div_iff_mul_le hq]; rw [mul_comm] at hprod; omega

/-- **The cover bound, per-column rows**: if every triple has `p₁` in a column piece
`i < n` and `p₂` in a row piece `k < K i` of that column's rows `b i`, then `W_j` is at
most the sum over the boxes of the fibre counts. -/
theorem switchedWGen_le_boxesCol (α β : ℝ) (j : Fin 2) (x : ℕ) (a : ℕ → ℝ)
    (b : ℕ → ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ)
    (hcov : ∀ t ∈ tripleSetGen α β j x, ∃ i ∈ range n, ∃ k ∈ range (K i),
      t.1 ∈ piece a x i ∧ t.2.1 ∈ piece (b i) x k) :
    (switchedWGen α β j x : ℝ) ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), ∑ p₁ ∈ piece a x i,
      ∑ p₂ ∈ piece (b i) x k, ((fiberPrimes x (p₁ * p₂)).card : ℝ) := by
  rw [switchedWGen_eq_card]
  have hsub : tripleSetGen α β j x ⊆ (range n).biUnion fun i => (range (K i)).biUnion fun k =>
      (piece a x i).biUnion fun p₁ => (piece (b i) x k).biUnion fun p₂ =>
        (fiberPrimes x (p₁ * p₂)).image fun p₃ => (p₁, p₂, p₃) := by
    intro t ht
    obtain ⟨i, hi, k, hk, h1, h2⟩ := hcov t ht
    have hp1 := (mem_primesRange.mp h1).1
    have hp2 := (mem_primesRange.mp h2).1
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨i, hi, k, hk, t.1, h1, t.2.1, h2, t.2.2,
      mem_fiberGen ht (Nat.mul_pos hp1.pos hp2.pos), rfl⟩
  have hlem : ∀ {ι γ : Type} [DecidableEq γ] (s : Finset ι) (t : ι → Finset γ),
      (((s.biUnion t).card : ℕ) : ℝ) ≤ ∑ i ∈ s, ((t i).card : ℝ) := by
    intro ι γ _ s t
    exact_mod_cast Finset.card_biUnion_le
  calc ((tripleSetGen α β j x).card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ _ := hlem _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => (hlem _ _).trans <|
        Finset.sum_le_sum fun k _ => (hlem _ _).trans <|
        Finset.sum_le_sum fun p₁ _ => (hlem _ _).trans <|
        Finset.sum_le_sum fun p₂ _ => Nat.cast_le.mpr Finset.card_image_le

/-! ### The per-column grid theorem -/

/-- The upper Riemann sum of a grid with per-column rows:
`Σᵢ Σ_{k < Kᵢ} (aᵢ₊₁/aᵢ − 1)(b i (k+1)/b i k − 1)/(1 − aᵢ₊₁ − b i (k+1))`. -/
noncomputable def gridSumCol (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ k ∈ range (K i),
    (a (i + 1) / a i - 1) * (b i (k + 1) / b i k - 1) / (1 - a (i + 1) - b i (k + 1))

theorem gridSumCol_const (a b : ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ) :
    gridSumCol a (fun _ => b) n K = gridSum a b n K := rfl

/-- **The per-column grid theorem**: a grid covering the pairs `(p₁, p₂)` of `T_j` at
`(α, β)`, column `i` with its own rows `b i`, and `aᵢ₊₁ + b i (k+1) ⩽ 7/10` on every box,
gives `W_j ⩽ (gridSumCol + η)·2x/log x` eventually. Conditional on
`siegelWalfisz_obligation`. -/
theorem switchedWGen_le_gridCol (hSW : siegelWalfisz_obligation) (α β : ℝ) (j : Fin 2)
    (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ)
    (ha : ∀ i ∈ range n, 0 < a i ∧ a i ≤ a (i + 1))
    (hb : ∀ i ∈ range n, ∀ k ∈ range (K i), 0 < b i k ∧ b i k ≤ b i (k + 1))
    (hab : ∀ i ∈ range n, ∀ k ∈ range (K i), a (i + 1) + b i (k + 1) ≤ 7 / 10)
    (hcov : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSetGen α β j x, ∃ i ∈ range n, ∃ k ∈ range (K i),
      t.1 ∈ piece a x i ∧ t.2.1 ∈ piece (b i) x k)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (gridSumCol a b n K + η) * (2 * x / Real.log x) := by
  set u : ℕ → ℝ := fun i => a (i + 1) / a i - 1 with hu
  set v : ℕ → ℕ → ℝ := fun i k => b i (k + 1) / b i k - 1 with hv
  set c : ℕ → ℕ → ℝ := fun i k => 1 - a (i + 1) - b i (k + 1) with hcdef
  have hu0 : ∀ i ∈ range n, 0 ≤ u i := fun i hi => by
    obtain ⟨h0, h1⟩ := ha i hi
    simp only [hu]; rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have hv0 : ∀ i ∈ range n, ∀ k ∈ range (K i), 0 ≤ v i k := fun i hi k hk => by
    obtain ⟨h0, h1⟩ := hb i hi k hk
    simp only [hv]; rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have ha1 : ∀ i ∈ range n, 0 ≤ a (i + 1) := fun i hi => ((ha i hi).1.trans_le (ha i hi).2).le
  have hb1 : ∀ i ∈ range n, ∀ k ∈ range (K i), 0 ≤ b i (k + 1) := fun i hi k hk =>
    ((hb i hi k hk).1.trans_le (hb i hi k hk).2).le
  have hc0 : ∀ i ∈ range n, ∀ k ∈ range (K i), 3 / 10 ≤ c i k := fun i hi k hk => by
    have := hab i hi k hk; simp only [hcdef]; linarith
  set S := gridSumCol a b n K with hS
  set E : ℝ := ∑ i ∈ range n, ∑ k ∈ range (K i), (u i + v i k + 1) / c i k with hE
  have hS0 : 0 ≤ S := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => ?_
    have := hc0 i hi k hk
    exact div_nonneg (mul_nonneg (hu0 i hi) (hv0 i hi k hk))
      (by simp only [hcdef] at this; linarith)
  have hE0 : 0 ≤ E := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => ?_
    have := hc0 i hi k hk
    exact div_nonneg (by linarith [hu0 i hi, hv0 i hi k hk]) (by linarith)
  set ε : ℝ := min 1 (η / (S + 2 * E + 1)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (div_pos hη (by linarith))
  have hεη : ε * (S + 2 * E) ≤ η := by
    have h1 : ε ≤ η / (S + 2 * E + 1) := min_le_right _ _
    have h2 : ε * (S + 2 * E + 1) ≤ η := by
      rw [le_div_iff₀ (by linarith)] at h1; exact h1
    nlinarith
  have hsbAll : ∀ᶠ x : ℕ in atTop, ∀ i ∈ range n, ∀ k ∈ range (K i),
      ∑ p ∈ piece (b i) x k, (1 : ℝ) / p ≤ b i (k + 1) / b i k - 1 + ε := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact sum_piece_le (b i) (K i) (hb i hi) hε0
  filter_upwards [fiber_le_box hSW hε0, sum_piece_le a n ha hε0, hsbAll,
    hcov, eventually_ge_atTop 2] with x hbox hsa hsb hcx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlx : 0 < Real.log x := Real.log_pos hx1
  set M : ℝ := (1 + ε) * (2 * x / Real.log x) with hM
  have hM0 : 0 ≤ M := by positivity
  refine (switchedWGen_le_boxesCol α β j x a b n K hcx).trans ?_
  calc ∑ i ∈ range n, ∑ k ∈ range (K i), ∑ p₁ ∈ piece a x i, ∑ p₂ ∈ piece (b i) x k,
        ((fiberPrimes x (p₁ * p₂)).card : ℝ)
      ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), M / c i k *
          ((∑ p₁ ∈ piece a x i, (1 : ℝ) / p₁) * ∑ p₂ ∈ piece (b i) x k, (1 : ℝ) / p₂) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p₁ hp₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p₂ hp₂ => ?_
        obtain ⟨hp1, -, hp1b⟩ := mem_primesRange.mp hp₁
        obtain ⟨hp2, -, hp2b⟩ := mem_primesRange.mp hp₂
        have := hbox (a (i + 1)) (b i (k + 1)) (ha1 i hi) (hb1 i hi k hk) (hab i hi k hk) p₁ p₂
          hp1 hp2 hp1b hp2b
        refine this.trans_eq ?_
        simp only [hM, hcdef]
        have hp10 : (0 : ℝ) < p₁ := by exact_mod_cast hp1.pos
        have hp20 : (0 : ℝ) < p₂ := by exact_mod_cast hp2.pos
        have hc' : 1 - a (i + 1) - b i (k + 1) ≠ 0 := by
          have := hc0 i hi k hk; simp only [hcdef] at this; linarith
        field_simp
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (K i), M / c i k * ((u i + ε) * (v i k + ε)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
        have hc' := hc0 i hi k hk
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM0 (by linarith))
        have h1 := hsa i hi
        have h2 := hsb i hi k hk
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun p _ => by positivity)
          (by linarith [hu0 i hi])
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (K i),
          M * ((u i * v i k) / c i k + ε * ((u i + v i k + 1) / c i k)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
        have hc' := hc0 i hi k hk
        have hcpos : 0 < c i k := by linarith
        have e1 : M / c i k * ((u i + ε) * (v i k + ε)) =
            M * (u i * v i k / c i k + ε * ((u i + v i k + ε) / c i k)) := by
          field_simp; ring
        rw [e1]
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hM0
        refine mul_le_mul_of_nonneg_left ?_ hε0.le
        have : ε ≤ 1 := min_le_left _ _
        exact div_le_div_of_nonneg_right (by linarith) hcpos.le
    _ = M * (S + ε * E) := by
        have hSE : S + ε * E = ∑ i ∈ range n, ∑ k ∈ range (K i),
            (u i * v i k / c i k + ε * ((u i + v i k + 1) / c i k)) := by
          rw [hS, hE, gridSumCol, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [hSE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (S + η) * (2 * x / Real.log x) := by
        have h2x : 0 ≤ 2 * (x : ℝ) / Real.log x := by positivity
        have h1 : (1 + ε) * (S + ε * E) = S + ε * S + ε * E + ε * (ε * E) := by ring
        have h2 : ε * (ε * E) ≤ ε * E := by
          have := mul_nonneg hε0.le hE0
          have : ε ≤ 1 := min_le_left _ _
          nlinarith
        have h3 : (1 + ε) * (S + ε * E) ≤ S + η := by
          rw [h1]; nlinarith
        have h4 : M * (S + ε * E) = ((1 + ε) * (S + ε * E)) * (2 * x / Real.log x) := by
          simp only [hM]; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right h3 h2x

/-- **Consistency**: the statement of the frozen `switchedW_le_grid`, derived from the
per-column theorem at `(1/10, 997/3000)` with every column's rows equal to `b`. A check,
not a replacement. -/
theorem switchedW_le_grid_of_gridCol (hSW : siegelWalfisz_obligation) (j : Fin 2)
    (a b : ℕ → ℝ) (n : ℕ) (K : ℕ → ℕ) (Kmax : ℕ)
    (ha : ∀ i ∈ range n, 0 < a i ∧ a i ≤ a (i + 1))
    (hb : ∀ k ∈ range Kmax, 0 < b k ∧ b k ≤ b (k + 1))
    (hK : ∀ i ∈ range n, K i ≤ Kmax)
    (hab : ∀ i ∈ range n, ∀ k ∈ range (K i), a (i + 1) + b (k + 1) ≤ 7 / 10)
    (hcov : ∀ᶠ x : ℕ in atTop, ∀ t ∈ tripleSet j x, ∃ i ∈ range n, ∃ k ∈ range (K i),
      t.1 ∈ piece a x i ∧ t.2.1 ∈ piece b x k)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (switchedW j x : ℝ) ≤ (gridSum a b n K + η) * (2 * x / Real.log x) :=
  switchedWGen_le_gridCol hSW (1 / 10) (997 / 3000) j a (fun _ => b) n K ha
    (fun i hi k hk => hb k (Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le (hK i hi)))) hab hcov hη

end PsiQ2.SwitchedMassGen
