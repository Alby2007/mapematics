import PsiQ2.SophieGermain.LowerBound.SwitchedDistribution
import PsiQ2.SophieGermain.LowerBound.ChenParamsGen

/-!
# Brief 99, WS1: the switched sequence for general exponents

The frozen switched sequence (Brief 75, `SwitchedDistribution.lean`) uses the thresholds
`zN = ⌈x^{1/10}⌉` and `yN = ⌈x^{997/3000}⌉`. This file defines it for general `(α, β)`,
with `zGen α` and `yGen β` (`ChenParamsGen.lean`) in their place:
* `switchedTriplesGen α β j x m`, `switchedAGen`, `switchedWGen`, `switchedWCoprimeGen`,
  `switchedClassGen` and `switchedRemSumGen`;
* `switchedDistributionGen_obligation α β`, the frozen obligation's statement at
  `(α, β)`.

The values `[2x + 3, 4x + 3)` (`switchedValues`), the level `x^{499/1000}`
(`switchedLevel`) and `N = 4x + 3` (`NS`) do not depend on the exponents and are reused.

At `(1/10, 997/3000)` every definition is the frozen one, by `rfl` (`switchedTriplesGen_frozen`
and the lines after it). `switchedDistributionGen_obligation` is a definition of a
statement, not an assumption; it is discharged from Siegel–Walfisz in
`SwitchedBVGen.lean`.
-/

namespace PsiQ2.SwitchedDistributionGen

open Finset Real PsiQ2.SwitchedDistribution PsiQ2.ChenParamsGen

/-- The triples of `T_j` at exponents `(α, β)`: `chenTriplesSmall` (`j = 0`) and
`chenTriplesLarge` (`j = 1`) at `z = ⌈x^α⌉`, `y = ⌈x^β⌉`, `N = 4x + 3`. -/
noncomputable def switchedTriplesGen (α β : ℝ) (j : Fin 2) (x m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if j = 0 then chenTriplesSmall (zGen α x) (yGen β x) (NS x) m
  else chenTriplesLarge (zGen α x) (yGen β x) (NS x) m

/-- The number of representations of `m` in the range of `T_j`. -/
noncomputable def switchedAGen (α β : ℝ) (j : Fin 2) (x m : ℕ) : ℕ :=
  (switchedTriplesGen α β j x m).card

/-- `W_j(x) = Σ_{2x+3 ⩽ m < 4x+3} a_j(x, m)`. -/
noncomputable def switchedWGen (α β : ℝ) (j : Fin 2) (x : ℕ) : ℕ :=
  ∑ m ∈ switchedValues x, switchedAGen α β j x m

/-- `W_j^{(r)}(x)`, the same sum over the `m` coprime to `r`. -/
noncomputable def switchedWCoprimeGen (α β : ℝ) (j : Fin 2) (x r : ℕ) : ℕ :=
  ∑ m ∈ (switchedValues x).filter (fun m => Nat.Coprime m r), switchedAGen α β j x m

/-- The class sum `Σ_{m ≡ 1 (mod 2r)} a_j(x, m)`. -/
noncomputable def switchedClassGen (α β : ℝ) (j : Fin 2) (x r : ℕ) : ℕ :=
  ∑ m ∈ (switchedValues x).filter (fun m => m ≡ 1 [MOD 2 * r]), switchedAGen α β j x m

/-- The remainder sum at level `x^{499/1000}`. -/
noncomputable def switchedRemSumGen (α β : ℝ) (j : Fin 2) (x : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 ⌊switchedLevel x⌋₊).filter Squarefree,
    |(switchedClassGen α β j x r : ℝ) -
      (switchedWCoprimeGen α β j x r : ℝ) / (Nat.totient (2 * r) : ℝ)|

theorem mem_switchedTriplesGen_zero {α β : ℝ} {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriplesGen α β 0 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      zGen α x ≤ p₁ ∧ p₁ < yGen β x ∧ yGen β x ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ NS x ∧ zGen α x ≤ p₃ ∧
      p₁ ≤ m ∧ p₂ ≤ m ∧ p₃ ≤ m := by
  simp only [switchedTriplesGen]
  exact mem_chenTriplesSmall

theorem mem_switchedTriplesGen_one {α β : ℝ} {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriplesGen α β 1 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      yGen β x ≤ p₁ ∧ p₁ ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ NS x ∧ zGen α x ≤ p₃ ∧
      p₁ ≤ m ∧ p₂ ≤ m ∧ p₃ ≤ m := by
  simp only [switchedTriplesGen, (by decide : (1 : Fin 2) ≠ 0), ite_false]
  exact mem_chenTriplesLarge

/-! ### Anchors at the frozen exponents -/

theorem switchedTriplesGen_frozen :
    switchedTriplesGen (1 / 10) (997 / 3000) = switchedTriples := rfl

theorem switchedAGen_frozen : switchedAGen (1 / 10) (997 / 3000) = switchedA := rfl

theorem switchedWGen_frozen : switchedWGen (1 / 10) (997 / 3000) = switchedW := rfl

theorem switchedWCoprimeGen_frozen :
    switchedWCoprimeGen (1 / 10) (997 / 3000) = switchedWCoprime := rfl

theorem switchedClassGen_frozen : switchedClassGen (1 / 10) (997 / 3000) = switchedClass := rfl

theorem switchedRemSumGen_frozen : switchedRemSumGen (1 / 10) (997 / 3000) = switchedRemSum :=
  rfl

end PsiQ2.SwitchedDistributionGen

namespace PsiQ2

open SwitchedDistributionGen

/-- **The switched distribution at exponents `(α, β)`**: the statement of
`switchedDistribution_obligation` with the general triples. A definition of a statement,
not an assumption; `switchedDistributionGen_frozen_iff` identifies it with the frozen
obligation at `(1/10, 997/3000)`, and `SwitchedBVGen.lean` derives it from
Siegel–Walfisz. -/
def switchedDistributionGen_obligation (α β : ℝ) : Prop :=
  ∀ j : Fin 2, ∀ A : ℝ, 0 < A → ∀ᶠ x : ℕ in Filter.atTop,
    switchedRemSumGen α β j x ≤ x / Real.log x ^ A

theorem switchedDistributionGen_frozen_iff :
    switchedDistributionGen_obligation (1 / 10) (997 / 3000) ↔
      switchedDistribution_obligation := Iff.rfl

end PsiQ2
