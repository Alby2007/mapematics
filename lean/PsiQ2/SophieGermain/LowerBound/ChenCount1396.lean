import PsiQ2.SophieGermain.LowerBound.SwitchedGrid1396

/-!
# The quantitative Chen endpoint with factor size `X^{13/96}` (Brief 102, WS2)

The general assembly `ChenAssemblyGen.chenCountGen_lower_of` (WS1), instantiated at
`(α, β) = (13/96, 29/100)` with budget `c = 1/100` (doubled units):

* the sieve side and the switched side come from the general theorems of Briefs 98–99, whose
  side conditions hold here: `1/10 ⩽ 13/96 ⩽ 1/6`, `θ = 499/1000 ⩽ 6α = 13/16`,
  `α + β = 1021/2400 ∈ [2/5, θ]`, `1/4 ⩽ β ⩽ 1995/6000`, `α + 3β = 2413/2400 ⩾ 201/200`;
* the switched masses from the grids of `SwitchedGrid1396.lean` (`switchedMass1396_le`),
  whose covers use the threshold `2001/2000`, and every box has `a + b ⩽ 7/10`;
* the margin `chenMarginD1396_ge`, `⩾ 1/100`, the full budget.

**`chenCount1396_lower`**: for all large `X`, at least `vConst·2e^γ/1600 · X/(log X)²` primes
`p ∈ (X, 2X]` have `2p + 1` with at most two prime factors counted with multiplicity, every
prime factor `r` of `2p + 1` satisfying `X^{13/96} ⩽ r`. No premises. The constant is
Theorem 41's `K`. **`X₀` is ineffective** (Siegel–Walfisz, hence Siegel's theorem).

`13/96 ≈ 0.1354` is the largest exponent Brief 101's computation found at grid resolution
`1/400` with the full budget; it is no exponent from the literature, whose `t^{3/11}` is not
reached. This is a formalisation of Chen's argument at another parameter, not new. Nothing
here concerns `2p + 1` prime; the Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount1396

open Finset Filter Real PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.ChenPositiveCount PsiQ2.ChenParamsGen PsiQ2.ChenCount
  PsiQ2.ChenAssemblyGen PsiQ2.SwitchedGrid1396

open scoped Classical in
/-- **The count at `X^{13/96}`, conditional** on `linearSieve_obligation` (GSM 203 p. 202)
and `siegelWalfisz_obligation`: for all large `X`, at least `vConst·2e^γ/1600 · X/(log X)²`
primes `p ∈ (X, 2X]` have `2p + 1` with at most two prime factors (counted with
multiplicity), every one of them at least `X^{13/96}`. Both obligations are proved in the
library; `chenCount1396_lower` is the instance. -/
theorem chenCount1396_lower_of (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCountGen_lower_of hLS hSW (α := 13 / 96) (β := 29 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) switchedDensity1396 switchedDensity1396_nonneg
    (fun j η hη => switchedMass1396_le hSW j hη) (c := 1 / 100) (by norm_num)
    chenMarginD1396_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  ring

open scoped Classical in
/-- **The quantitative Chen endpoint for `2p + 1` with factor size `X^{13/96}`, with no
premises.** For all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]` have `2p + 1` a
product of at most two primes (counted with multiplicity), every prime factor `r` of
`2p + 1` satisfying `X^{13/96} ⩽ r`, where

`K = vConst·2e^γ/1600 ≈ 3.6·10⁻⁸`, `vConst = exp(−(6/log 2 + 2 − log log 2))`,

the constant of `chenCount_lower` (Theorem 41) and of `chenCount8_lower`. **`X₀` is
ineffective** (Siegel–Walfisz, hence Siegel's theorem). A formalisation of Chen's argument
at sifting exponent `13/96`, not new; the literature's `t^{3/11}` is not reached. It says
nothing about primes `p` with `2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCount1396_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r).card : ℝ) :=
  chenCount1396_lower_of linearSieve_proved siegelWalfisz_proved

open scoped Classical in
/-- **The same, with multiplicity in the statement**: `IsAlmostPrime 2 (2p + 1)` unfolded to
`2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`; `primeFactorsList` lists the prime
factors with multiplicity. No premises. -/
theorem chenCount1396_lower_omega : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount1396_lower
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r) := fun p hp => by
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

open scoped Classical in
/-- The count of `chenCount1396_lower` as a named definition. -/
noncomputable def chenCount1396 (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r).card

open scoped Classical in
/-- `chenCount1396` is the explicit filter of `chenCount1396_lower`, by definition. -/
theorem chenCount1396_eq (X : ℕ) :
    chenCount1396 X =
      ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r).card := rfl

/-- `chenCount1396_lower` for the named count. No premises. -/
theorem chenCount1396_lower_named : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount1396 X :=
  chenCount1396_lower

end PsiQ2.ChenCount1396
