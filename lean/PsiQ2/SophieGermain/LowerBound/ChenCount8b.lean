import PsiQ2.SophieGermain.LowerBound.SwitchedGrid8b
import PsiQ2.SophieGermain.LowerBound.ChenCount8

/-!
# The count at `X^{1/8}` with a larger constant (Brief 102, WS3)

The general assembly `ChenAssemblyGen.chenCountGen_lower_of` (WS1), instantiated at
`(α, β) = (1/8, 147/500)` with budget `c = 3/200` (doubled units):

* side conditions: `1/10 ⩽ 1/8 ⩽ 1/6`, `θ = 499/1000 ⩽ 6α = 3/4`, `α + β = 419/1000 ∈ [2/5, θ]`,
  `1/4 ⩽ β ⩽ 1995/6000`, `α + 3β = 1007/1000 ⩾ 201/200`;
* the switched masses from the grids of `SwitchedGrid8b.lean` (`switchedMass8b_le`);
* the margin `chenMarginD8b_ge`, `⩾ 3/200`.

**`chenCount8b_lower`**: for all large `X`, at least `(3/2)·vConst·2e^γ/1600 · X/(log X)²`
primes `p ∈ (X, 2X]` have `2p + 1` with at most two prime factors counted with multiplicity,
every one at least `X^{1/8}`. No premises. The constant is `(c/(1/100))·K` with `c = 3/200`,
one and a half times `chenCount8_lower`'s `K₈`; the counted set is the same. **`X₀` is
ineffective** (Siegel–Walfisz, hence Siegel's theorem).

The switching exponent `β = 147/500` instead of Brief 100's `3/10` is a parameter choice
(Brief 101, notes §56.4); the factor size is the same `X^{1/8}`. Not new; nothing here
concerns `2p + 1` prime, and the Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount8b

open Finset Filter Real PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.ChenPositiveCount PsiQ2.ChenParamsGen PsiQ2.ChenCount
  PsiQ2.ChenAssemblyGen PsiQ2.SwitchedGrid8b

open scoped Classical in
/-- **The count at `X^{1/8}`, conditional** on `linearSieve_obligation` (GSM 203 p. 202)
and `siegelWalfisz_obligation`: for all large `X`, at least
`(3/2)·vConst·2e^γ/1600 · X/(log X)²`
primes `p ∈ (X, 2X]` have `2p + 1` with at most two prime factors (counted with
multiplicity), every one of them at least `X^{1/8}`. Both obligations are proved in the
library; `chenCount8b_lower` is the instance. -/
theorem chenCount8b_lower_of (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCountGen_lower_of hLS hSW (α := 1 / 8) (β := 147 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) switchedDensity8b switchedDensity8b_nonneg
    (fun j η hη => switchedMass8b_le hSW j hη) (c := 3 / 200) (by norm_num)
    chenMarginD8b_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  ring

open scoped Classical in
/-- **The quantitative Chen endpoint for `2p + 1` with factor size `X^{1/8}`, with no
premises, with constant `K₈′ = (3/2)·K`.** For all large `X`, at least `K₈′·X/(log X)²`
primes `p ∈ (X, 2X]` have `2p + 1` a product of at most two primes (counted with
multiplicity), every prime factor `r` of `2p + 1` satisfying `X^{1/8} ⩽ r`, where

`K₈′ = (3/200)/(1/100) · vConst·2e^γ/1600 = (3/2)·vConst·2e^γ/1600 ≈ 5.4·10⁻⁸`,
`vConst = exp(−(6/log 2 + 2 − log log 2))`;

one and a half times the constant of `chenCount8_lower` (whose statement is kept unchanged),
for the same counted set. **`X₀` is ineffective** (Siegel–Walfisz, hence Siegel's theorem).
A formalisation of Chen's argument at sifting exponent `1/8` with switching exponent
`147/500`, not new; the literature's `t^{3/11}` is not reached. It says nothing about primes
`p` with `2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCount8b_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
        Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) :=
  chenCount8b_lower_of linearSieve_proved siegelWalfisz_proved

open scoped Classical in
/-- **The same, with multiplicity in the statement**: `IsAlmostPrime 2 (2p + 1)` unfolded to
`2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`; `primeFactorsList` lists the prime
factors with multiplicity. No premises. -/
theorem chenCount8b_lower_omega : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
        Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount8b_lower
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r) := fun p hp => by
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

/-- `chenCount8b_lower` for Brief 100's named count `chenCount8`, which is the same set. No
premises. -/
theorem chenCount8b_lower_named : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
        Real.log X ^ 2 ≤ ChenCount8.chenCount8 X :=
  chenCount8b_lower

/-- **The ratio**: the constant of `chenCount8b_lower` is `(c₈′/(1/100))·K₈` with
`c₈′ = 3/200`, that is `3/2` times the constant `K₈` of `chenCount8_lower`. -/
theorem chenCount8b_const_ratio :
    3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) =
      (3 / 200) / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) ∧
    3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) -
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 =
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 3200 := by
  constructor <;> ring

/-- **`chenCount8_lower`'s statement as a corollary** of `chenCount8b_lower`, since
`K₈ ⩽ (3/2)·K₈`. Brief 100's theorem itself is kept unchanged. No premises. -/
theorem chenCount8_lower_of_8b : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      ChenCount8.chenCount8 X := by
  obtain ⟨X₀, h⟩ := chenCount8b_lower_named
  refine ⟨X₀, fun X hX => le_trans ?_ (h X hX)⟩
  have hK : 0 ≤ vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 := by
    have := vConst_pos; positivity
  have hq : 0 ≤ (X : ℝ) / Real.log X ^ 2 := by positivity
  have e1 : vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
      Real.log X ^ 2 = vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 *
        ((X : ℝ) / Real.log X ^ 2) := by ring
  have e2 : 3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
      Real.log X ^ 2 = 3 / 2 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
        ((X : ℝ) / Real.log X ^ 2) := by ring
  rw [e1, e2]
  nlinarith

end PsiQ2.ChenCount8b
