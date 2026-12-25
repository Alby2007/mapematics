import PsiQ2.SophieGermain.LowerBound.SwitchedDistribution
import PsiQ2.SophieGermain.LowerBound.ChenMainTerms

/-!
# Brief 98, WS1: the parameters of Chen's chain for general exponents

The frozen chain (Briefs 74–93) fixes the sifting exponent `α = 1/10`
(`z = ⌈x^{1/10}⌉`) and the switching exponent `β = 997/3000`. This file defines the
thresholds for general `(α, β)`:
* `zGen α x = ⌈x^α⌉₊` and `yGen β x = ⌈x^β⌉₊`, the integer thresholds;
* `zChenGen α x = x^α` and `P1Gen α x`, the odd primes below it.

At the frozen parameters these are `zN`, `yN`, `zChen` and `P1` (`zGen_tenth`, …), by
`rfl`.

`ChenAdmissible α β θ` records, as Lean propositions, the constraints that the frozen
statements impose on `(α, β)` at sieve level `x^θ` (notes §52.0):
* `0 < α ⩽ β ⩽ 1/3`;
* `201/200 ⩽ α + 3β`, so that `z·y³ > 4x + 3` eventually
  (`four_mul_add_three_lt_of`);
* `2/5 ⩽ α + β`, for the switched pairs (`rpow_two_fifths_le_zN_mul_yN`);
* `β ⩽ θ − α`, so that each `S₂` piece has `u = (θ − t)/α ⩾ 1`.

Both `(1/8, 3/10)` and the frozen `(1/10, 997/3000)` are admissible at `θ = 499/1000`.
Definitions and elementary facts only; no analytic input.
-/

namespace PsiQ2.ChenParamsGen

open Finset Real PsiQ2.MertensPowerRange PsiQ2.SwitchedDistribution PsiQ2.ChenMainTerms

/-! ### The thresholds -/

/-- `z = ⌈x^α⌉`. -/
noncomputable def zGen (α : ℝ) (x : ℕ) : ℕ := ⌈(x : ℝ) ^ α⌉₊

/-- `y = ⌈x^β⌉`. -/
noncomputable def yGen (β : ℝ) (x : ℕ) : ℕ := ⌈(x : ℝ) ^ β⌉₊

/-- The real sifting level `x^α`. -/
noncomputable def zChenGen (α : ℝ) (x : ℕ) : ℝ := (x : ℝ) ^ α

/-- The sifting set: the odd primes below `x^α`. -/
noncomputable def P1Gen (α : ℝ) (x : ℕ) : Finset ℕ := oddPrimesBelow (zChenGen α x)

theorem le_zGen_iff {α : ℝ} {x q : ℕ} : zGen α x ≤ q ↔ (x : ℝ) ^ α ≤ q := Nat.ceil_le

theorem lt_yGen_iff {β : ℝ} {x q : ℕ} : q < yGen β x ↔ (q : ℝ) < (x : ℝ) ^ β := Nat.lt_ceil

theorem le_yGen_iff {β : ℝ} {x q : ℕ} : yGen β x ≤ q ↔ (x : ℝ) ^ β ≤ q := Nat.ceil_le

theorem mem_P1Gen {α : ℝ} {x q : ℕ} :
    q ∈ P1Gen α x ↔ q.Prime ∧ q ≠ 2 ∧ (q : ℝ) < zChenGen α x :=
  mem_oddPrimesBelow

theorem zChenGen_nonneg (α : ℝ) (x : ℕ) : 0 ≤ zChenGen α x :=
  Real.rpow_nonneg (Nat.cast_nonneg x) _

/-- `(x^α)^u = x^{αu}`. -/
theorem zChenGen_rpow (α : ℝ) (x : ℕ) (u : ℝ) : zChenGen α x ^ u = (x : ℝ) ^ (α * u) := by
  unfold zChenGen
  rw [← Real.rpow_mul (Nat.cast_nonneg x)]

/-- At `u = θ/α` the level is `x^θ`. -/
theorem zChenGen_rpow_level {α : ℝ} (hα : α ≠ 0) (x : ℕ) (θ : ℝ) :
    zChenGen α x ^ (θ / α) = (x : ℝ) ^ θ := by
  rw [zChenGen_rpow]
  congr 1
  field_simp

/-! ### Anchors at the frozen parameters -/

theorem zGen_tenth : zGen (1 / 10) = zN := rfl

theorem yGen_frozen : yGen (997 / 3000) = yN := rfl

theorem zChenGen_tenth : zChenGen (1 / 10) = zChen := rfl

theorem P1Gen_tenth : P1Gen (1 / 10) = P1 := rfl

/-! ### The admissible region -/

/-- **The admissible exponents** at sieve level `x^θ`, as read from the frozen statements
(notes §52.0). -/
structure ChenAdmissible (α β θ : ℝ) : Prop where
  pos : 0 < α
  le : α ≤ β
  le_third : β ≤ 1 / 3
  numerology : 201 / 200 ≤ α + 3 * β
  pairs : 2 / 5 ≤ α + β
  pieces : β ≤ θ - α

/-- `(1/8, 3/10)` is admissible at `θ = 499/1000`. -/
theorem admissible_eight : ChenAdmissible (1 / 8) (3 / 10) (499 / 1000) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The frozen parameters `(1/10, 997/3000)` are admissible at `θ = 499/1000`. -/
theorem admissible_tenth : ChenAdmissible (1 / 10) (997 / 3000) (499 / 1000) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end PsiQ2.ChenParamsGen
