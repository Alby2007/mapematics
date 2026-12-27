import PsiQ2.SophieGermain.LowerBound.ChenMargin311
import PsiQ2.SophieGermain.LowerBound.ChenChain1396

/-!
# Brief 110, WS4: the count with every prime factor at least `X^{3/11}`, conditional on `H`

New file; no frozen declaration is edited.

**The statement.** `chenCount311_lower_of` is **conditional on `H`**, here
`wellFactorableLevel_obligation (29/50)`, an open analytic hypothesis (a well-factorable
distribution statement for `2p + 1`); it is not proved here, and no proof of it is known to us
for the residue class `−2̄ mod q`. Granting `H`, for all large `X` the number of primes
`p ∈ (X, 2X]` such that `2p + 1` has at most two prime factors counted with multiplicity and
every prime factor of `2p + 1` is at least `X^{3/11}` is at least

`vConst · (2e^γ)/1600 · X/(log X)²`,

the constant of Theorem 41 (`K`): the constant of Brief 109's `chenCount311_lower_of_margin`
at `c = 1/100`, where `c/(1/100) = 1`.

**What it is made of.** `chenCount311_lower_of_margin` (Brief 109, from `H`), the mass bound
`switchedMass311_le_proved` (WS2, no premises, with `D₁³¹¹ = 8484/100000`) and the margin
`chenMargin311_ge` (WS3, no premises, `1/100 ⩽ chenMarginDiagL (3/11) (579/1000) D₁³¹¹`).
The only open premise of the theorem is `H`. The unconditional consequences at the end (the
monotone chain down to `chenCount`) are not about the `3/11` count's lower bound; they only say
the `3/11` count is at most the smaller counts.

**What it is not.** Not an unconditional count; not a statement about `2p + 1` prime; not
evidence for the Sophie Germain conjecture. The literature attributes the exponent `3/11` to
Friedlander–Iwaniec (opened and read at the page in Brief 103); this is a conditional formal
derivation along this project's own route and says nothing about their method.
-/

namespace PsiQ2.ChenCount311

open Finset Real PsiQ2.MertensTwoSided PsiQ2.ChenCount PsiQ2.ChenCountExponent
  PsiQ2.ChenCountExponent2 PsiQ2.ChenCount8 PsiQ2.ChenCount1396 PsiQ2.WellFactorableHyp
  PsiQ2.SwitchedGrid311 PsiQ2.ChenMargin311 PsiQ2.ChenAssemblyL PsiQ2.ChenChain1396

open scoped Classical in
/-- **The count at `X^{3/11}`, conditional on `H = wellFactorableLevel_obligation (29/50)`**
(open; not known for the class `−2̄ mod q`): for all large `X`,
`vConst·(2e^γ)/1600 · X/(log X)² ⩽ #{p ∈ (X, 2X] : p prime, 2p + 1 has at most two prime
factors, every prime factor of 2p + 1 is ⩾ X^{3/11}}`. Not unconditional; not evidence toward
the Sophie Germain conjecture. -/
theorem chenCount311_lower_of (hH : wellFactorableLevel_obligation (29 / 50)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount311_lower_of_margin hH switchedDensity311
    switchedDensity311_nonneg switchedMass311_le_proved (c := 1 / 100) (by norm_num)
    chenMargin311_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  rw [show (1 / 100 : ℝ) / (1 / 100) = 1 by norm_num, one_mul]

open scoped Classical in
/-- **The same, with multiplicity in the statement**: `IsAlmostPrime 2 (2p + 1)` unfolded to
`2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`; `primeFactorsList` lists the prime factors
with multiplicity. Conditional on `H` exactly as `chenCount311_lower_of`. -/
theorem chenCount311_lower_of_omega (hH : wellFactorableLevel_obligation (29 / 50)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount311_lower_of hH
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r) := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

open scoped Classical in
/-- The count of `chenCount311_lower_of` as a named definition. -/
noncomputable def chenCount311 (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card

open scoped Classical in
/-- `chenCount311` is the explicit filter of `chenCount311_lower_of`, by definition. -/
theorem chenCount311_eq (X : ℕ) :
    chenCount311 X =
      ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card := rfl

/-- `chenCount311_lower_of` for the named count. Conditional on `H`. -/
theorem chenCount311_lower_named (hH : wellFactorableLevel_obligation (29 / 50)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
        chenCount311 X :=
  chenCount311_lower_of hH

/-! ### The chain down to the earlier counts (unconditional) -/

/-- For `X ⩾ 1`, `chenCount311 X ⩽ chenCount1396 X`: a prime factor at least `X^{3/11}` is at
least `X^{13/96}`, since `13/96 < 3/11`. Unconditional. -/
theorem chenCount311_le_chenCount1396 {X : ℕ} (hX : 1 ≤ X) :
    chenCount311 X ≤ chenCount1396 X := by
  classical
  unfold chenCount311 chenCount1396
  apply card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- **The chain**, for `X ⩾ 1`:
`chenCount311 ⩽ chenCount1396 ⩽ chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽
chenCount`. Unconditional. -/
theorem chenCount311_chain {X : ℕ} (hX : 1 ≤ X) :
    chenCount311 X ≤ chenCount1396 X ∧ chenCount1396 X ≤ chenCount8 X ∧
      chenCount8 X ≤ chenCountExp2 X ∧ chenCountExp2 X ≤ chenCountExp X ∧
        chenCountExp X ≤ chenCountRough X ∧ chenCountRough X ≤ chenCount X :=
  ⟨chenCount311_le_chenCount1396 hX, chenCount1396_chain hX⟩

end PsiQ2.ChenCount311
