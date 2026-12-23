import PsiQ2.SophieGermain.LowerBound.ChenDistribution

/-!
# Non-concentration at the `2p + 1` instance is degenerate (Brief 72, WS1)

`nonConcentration_obligation` (Brief 48, frozen) compares `msBTotal x B`, the number
of `n ∈ [x, 2x)` with `2n + 3 ∈ B`, with `msBValueCount x B`, the number of
`m ∈ [2x + 3, 4x + 3)` in `B`. The map `n ↦ 2n + 3` sends the first set injectively
into the second, for every `B`. So the first count never exceeds the second, and the
obligation holds with no hypothesis and threshold `0`.

This is a statement about how degenerate the registered instance is (`ω ≡ 1`,
`u₂ = 2`). It carries none of the density content (6.3) of [MS2017], and it is not
a Chen-type advance. `docs/corrections.md` records the point.

With it, the Chen chain of Brief 71 needs three hypotheses:
`siegelWalfisz_obligation`, `almostPrimeDistribution_obligation` and
`chenL3MissingSpan`. It remains conditional, and no positive Chen-weighted count
is proved.
-/

namespace PsiQ2

open Finset

attribute [local instance] Classical.propDecidable

namespace NonConcentration

/-- For every `B`, the switched mass is at most the value count: `n ↦ 2n + 3` maps
`{n ∈ [x, 2x) : 2n + 3 ∈ B}` injectively into `{m ∈ [2x + 3, 4x + 3) : m ∈ B}`. -/
theorem msBTotal_le_msBValueCount (x : ℕ) (B : ℕ → Prop) [DecidablePred B] :
    msBTotal x B ≤ msBValueCount x B := by
  unfold msBTotal msBValueCount
  refine Finset.card_le_card_of_injOn (fun n => 2 * n + 3) ?_ ?_
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hn
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro a _ b _ hab
    simp only at hab
    omega

/-- **Non-concentration, proved outright.** The registered obligation holds with no
hypothesis, because at this instance its two counts are compared by an injection.
This says the registration is degenerate; it does not prove [MS2017]'s density
(6.3), and it is no step toward a positive Chen-weighted count. -/
theorem nonConcentration_obligation_holds : nonConcentration_obligation := by
  intro ε _ _ c hc
  refine ⟨0, fun x _ => ⟨?_, ?_⟩⟩
  all_goals
    refine le_trans (Nat.cast_le.mpr (msBTotal_le_msBValueCount _ _)) ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

/-- **The Chen chain with three hypotheses.** Brief 71's endpoint with
`nonConcentration_obligation` discharged. Conditional on `siegelWalfisz_obligation`
(not proved, ineffective), `almostPrimeDistribution_obligation` and
`chenL3MissingSpan`; no positive Chen-weighted count is proved, the positivity
living inside `chenL3MissingSpan`. Chen's theorem is known; this is not evidence
about Sophie Germain primes. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched
    (hSW : siegelWalfisz_obligation) (hAP : almostPrimeDistribution_obligation)
    (hgap : chenL3MissingSpan) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  ChenDistribution.exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap
    hSW hAP nonConcentration_obligation_holds hgap P₀

end NonConcentration

end PsiQ2
