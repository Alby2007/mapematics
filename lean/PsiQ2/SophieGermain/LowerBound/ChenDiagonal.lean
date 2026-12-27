import PsiQ2.SophieGermain.LowerBound.ChenAssemblyGen

/-!
# Brief 109, WS2: the Chen weighted sum on the diagonal `β = α`

New file; no frozen declaration is edited. In Chen's device the sifting level is `z = ⌈x^α⌉`
and the switching level is `y = ⌈x^β⌉`. On the diagonal `β = α` the two coincide, so every
piece of the decomposition that lives on `[z, y)` is empty:

* `S2Gen_diag`: `S₂ = 0`. Its range `primesRange (x^α) (x^α)` has no element;
* `chenTriplesSmall_diag`, `switchedTGen_zero_diag`: the `j = 0` switched sum `T₀ = 0`, since
  `chenTriplesSmall z z` requires `z ⩽ p₁ < z`;
* `dyadicExcGen_diag`: the exceptional set is **empty** (not merely small): the primes `q`
  with `q² ∣ 2p + 1` are taken in `Ico z y = ∅`;
* `dyadicWeightedGen_ge_diag`: the weight identity `2S₁ − 2T₁ ⩽ Σ w`;
* `NS_lt_zGen_mul_yGen_cube_diag`: `N < z·y³` eventually, from `4α ⩾ 201/200`;
* `diag_count_le`: `Σ w / 2` is at most the number of primes `p ∈ (x, 2x]` with
  `Ω(2p + 1) ⩽ 2` and every prime factor at least `x^α`, for `x ⩾ 2` with `N < z·y³`. The
  square-free condition on `[z, y)` of `chenWeight2_pos_isAlmostPrime` is vacuous here.

Everything is unconditional and elementary. No count is claimed: these are the exact algebraic
simplifications of the weighted sum at `β = α`; nothing is new and nothing concerns the
distribution of primes.
-/

namespace PsiQ2.ChenDiagonal

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms
  PsiQ2.ChenParamsGen PsiQ2.ChenMainTermsGen PsiQ2.ChenSmallTermGen
  PsiQ2.SwitchedDistributionGen PsiQ2.SwitchedSieveGen PsiQ2.ChenCount PsiQ2.ChenDyadic8
  PsiQ2.ChenAssemblyGen

/-- **`S₂ = 0` on the diagonal**: the range of the small primes `[x^α, x^α)` is empty. -/
theorem S2Gen_diag (α : ℝ) (x : ℕ) : S2Gen α α x = 0 := by
  unfold S2Gen
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨_, h1, h2⟩ := mem_primesRange.mp hq
  unfold zChenGen at h1
  exact absurd h2 (not_lt.mpr h1)

/-- The small-type triples of `(z, z)` are empty: `z ⩽ p₁ < z` is impossible. -/
theorem chenTriplesSmall_diag (z N m : ℕ) : chenTriplesSmall z z N m = ∅ := by
  ext ⟨p₁, p₂, p₃⟩
  rw [mem_chenTriplesSmall]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨-, -, -, -, h1, h2, -⟩
  omega

/-- **`T₀ = 0` on the diagonal.** -/
theorem switchedTGen_zero_diag (α : ℝ) (x : ℕ) : switchedTGen α α 0 x = 0 := by
  unfold switchedTGen
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [switchedAGen_zero_eq]
  have : zGen α x = yGen α x := rfl
  rw [this, chenTriplesSmall_diag]
  simp

/-- **The exceptional set is empty on the diagonal**: the range `Ico z y` of the squares is
empty. -/
theorem dyadicExcGen_diag (α : ℝ) (x : ℕ) : dyadicExcGen α α x = ∅ := by
  unfold dyadicExcGen
  refine Finset.filter_eq_empty_iff.mpr fun p _ => ?_
  rintro ⟨q, hq, -⟩
  have h : zGen α x = yGen α x := rfl
  rw [Finset.mem_Ico, h] at hq
  omega

/-- **The weight identity on the diagonal**: `2S₁ − 2T₁ ⩽ Σ_p w(2p + 1)`
(`dyadicWeightedGen_ge` with `S₂ = T₀ = 0`). Unconditional. -/
theorem dyadicWeightedGen_ge_diag (α : ℝ) (x : ℕ) :
    2 * (S1Gen α x : ℝ) - 2 * switchedTGen α α 1 x ≤ dyadicWeightedGen α α x := by
  have h := dyadicWeightedGen_ge α α x
  rw [S2Gen_diag, switchedTGen_zero_diag] at h
  simpa using h

/-- **The numerology on the diagonal**: `4x + 3 < z·y³` eventually, from `4α ⩾ 201/200`. -/
theorem NS_lt_zGen_mul_yGen_cube_diag {α : ℝ} (hα : 0 < α) (hnum : 201 / 200 ≤ 4 * α) :
    ∀ᶠ x : ℕ in atTop, NS x < zGen α x * yGen α x ^ 3 :=
  NS_lt_zGen_mul_yGen_cubeGen hα (by linarith)

open scoped Classical in
/-- **The counting lemma on the diagonal**: for `x ⩾ 2` with `N < z·y³`, half the weighted sum
is at most the number of primes `p ∈ (x, 2x]` with `Ω(2p + 1) ⩽ 2` and every prime factor of
`2p + 1` at least `x^α`. Unconditional; no exception term. -/
theorem diag_count_le {α : ℝ} {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zGen α x * yGen α x ^ 3) :
    dyadicWeightedGen α α x / 2 ≤
      (((Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ α ≤ r).card : ℝ) := by
  have h := dyadicWeightedGen_sub_exc_le (le_refl α) hx hN
  rw [dyadicExcGen_diag] at h
  simpa using h

end PsiQ2.ChenDiagonal
