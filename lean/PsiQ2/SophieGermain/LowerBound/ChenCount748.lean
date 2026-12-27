import PsiQ2.SophieGermain.LowerBound.SwitchedGrid748

/-!
# The quantitative Chen endpoint with factor size `X^{7 / 48}` (Brief 116)

**Generated** by `tools/chen_exponent/grids116.py` (`emit 748`). The general assembly
`ChenAssemblyGen.chenCountGen_lower_of`, instantiated at `(α, β) = (7 / 48, 287 / 1000)` with
budget `c = 21 / 10000` (doubled units, so `c/(1/100) = 21/100` and the constant is ``(21/100)·K` with `K` Theorem 41's constant`):

* the side conditions hold here: `1/10 ⩽ 7 / 48 ⩽ 1/6`, `θ = 499/1000 ⩽ 6α`,
  `α + β ∈ [2/5, θ]`, `1/4 ⩽ β ⩽ 1995/6000`, `α + 3β ⩾ 201/200`;
* the switched masses come from the grids of `SwitchedGrid748.lean` (`switchedMass748_le`),
  at resolution `1/750`, cover threshold `100001 / 100000`, every box with `a + b ⩽ 7/10`;
* the margin `chenMarginD748_ge` (`⩾ 21 / 10000`, doubled units).

**`chenCount748_lower`**: for all large `X`, at least `21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) · X/(log X)²` primes
`p ∈ (X, 2X]` have `2p + 1` with at most two prime factors counted with multiplicity, every
prime factor `r` of `2p + 1` satisfying `X^{7 / 48} ⩽ r`. No premises. The constant is **`(21/100)·K`, smaller than Theorem 41's `K`**: this trades constant for exponent.
**`X₀` is ineffective** (Siegel–Walfisz, hence Siegel's theorem).

This is Chen's argument at another parameter, as in Briefs 100 and 102, not new; the
literature's `t^{3/11}` is not reached. Nothing here concerns `2p + 1` prime; the Sophie
Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount748

open Finset Filter Real PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.ChenPositiveCount PsiQ2.ChenParamsGen PsiQ2.ChenCount
  PsiQ2.ChenAssemblyGen PsiQ2.SwitchedGrid748

open scoped Classical in
/-- **The count at `X^{7 / 48}`, conditional** on `linearSieve_obligation` (GSM 203 p. 202)
and `siegelWalfisz_obligation`: for all large `X`, at least `21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) · X/(log X)²` primes
`p ∈ (X, 2X]` have `2p + 1` with at most two prime factors (counted with multiplicity), every
one of them at least `X^{7 / 48}`. Both obligations are proved in the library;
`chenCount748_lower` is the instance. -/
theorem chenCount748_lower_of (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCountGen_lower_of hLS hSW (α := 7 / 48) (β := 287 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) switchedDensity748 switchedDensity748_nonneg
    (fun j η hη => switchedMass748_le hSW j hη) (c := 21 / 10000) (by norm_num)
    chenMarginD748_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  ring

open scoped Classical in
/-- **The quantitative Chen endpoint for `2p + 1` with factor size `X^{7 / 48}`, with no
premises.** For all large `X`, at least `21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) · X/(log X)²` primes `p ∈ (X, 2X]` have
`2p + 1` a product of at most two primes (counted with multiplicity), every prime factor `r`
of `2p + 1` satisfying `X^{7 / 48} ⩽ r`, where `vConst = exp(−(6/log 2 + 2 − log log 2))` and
`K = vConst·2e^γ/1600 ≈ 3.6·10⁻⁸` is the constant of `chenCount_lower` (Theorem 41).
The constant is **`(21/100)·K`, smaller than Theorem 41's `K`**: this trades constant for exponent. **`X₀` is ineffective** (Siegel–Walfisz, hence Siegel's theorem). A formalisation of
Chen's argument at sifting exponent `7 / 48`, not new. It says nothing about primes `p` with
`2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCount748_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r).card : ℝ) :=
  chenCount748_lower_of linearSieve_proved siegelWalfisz_proved

open scoped Classical in
/-- **The same, with multiplicity in the statement**: `IsAlmostPrime 2 (2p + 1)` unfolded to
`2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`; `primeFactorsList` lists the prime
factors with multiplicity. No premises. -/
theorem chenCount748_lower_omega : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount748_lower
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r) := fun p hp => by
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

open scoped Classical in
/-- The count of `chenCount748_lower` as a named definition. -/
noncomputable def chenCount748 (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r).card

open scoped Classical in
/-- `chenCount748` is the explicit filter of `chenCount748_lower`, by definition. -/
theorem chenCount748_eq (X : ℕ) :
    chenCount748 X =
      ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((7 : ℝ) / 48) ≤ r).card := rfl

/-- `chenCount748_lower` for the named count. No premises. -/
theorem chenCount748_lower_named : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount748 X :=
  chenCount748_lower

end PsiQ2.ChenCount748
