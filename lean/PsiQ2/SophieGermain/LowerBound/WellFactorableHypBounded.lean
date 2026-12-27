import PsiQ2.SophieGermain.LowerBound.WellFactorableHyp

/-!
# The corrected distribution hypothesis `H` (Brief 112, WS0)

**The defect.** `wellFactorableLevel_obligation θ` (`WellFactorableHyp.lean`, Brief 104) begins
`∀ ε, 0 < ε → ∃ μ, 0 < μ ∧ μ < θ - ε ∧ …`. For `ε ≥ θ` no such `μ` exists, so the statement is
**false for every `θ`** (`wellFactorableLevel_obligation_false`). Found in Brief 111
(`docs/corrections.md`, notes §66.1); every theorem with that premise
(`chenMainGenWF_lower`, `chenMain311WF_lower`, `chenCount311_lower_of`, …) is therefore vacuously
true as stated. The old declarations are frozen by fingerprint and stay, as records of the defect.

**The correction (candidate C1 of notes §66.1, adopted in Brief 112).**
`wellFactorableLevelBounded_obligation θ` is **exactly** the old body with `ε < θ →` added after
`0 < ε →`. Nothing else changes: the same coefficient class `IwaniecCoeff`, lengths `splitM`,
`splitN`, sifting range, coprimality, remainder `bilinearRemainder`, total `msLogWeightSum` and
error. The bound matches, in spirit, the restriction `0 < ε < 1/3` of Iwaniec's Theorem 1
(Acta Arith. 37, p. 309).

**Status.** The corrected hypothesis is **open at `θ = 29/50`**, the level the `3/11` count needs.
Nothing here claims it is proved there. It is not the strength-corrected form of notes §66.1
(candidates C2a, C2b, not adopted): with C1 alone it is a single-split bilinear statement with
arbitrary coefficients, true or false on its merits (our analysis: implied by an
Elliott–Halberstam-type bound for `{2p + 1}`; stronger than the opened single-split fixed-class
theorems, notes §66.1). Not evidence toward the Sophie Germain conjecture.
-/

namespace PsiQ2

open WellFactorableHyp

/-- **The defect, as a theorem.** The encoded `wellFactorableLevel_obligation θ` is false for every
`θ`: take `ε = |θ| + 1`, then `μ < θ − ε < 0` contradicts `0 < μ`. See `docs/corrections.md`
(Brief 111) and `wellFactorableLevelBounded_obligation` for the repair. -/
theorem wellFactorableLevel_obligation_false (θ : ℝ) : ¬ wellFactorableLevel_obligation θ := by
  intro h
  obtain ⟨μ, hμ0, hμθ, -⟩ := h (|θ| + 1) (by positivity)
  have : θ ≤ |θ| := le_abs_self θ
  linarith

/-- **OBLIGATION (open at `29/50`): the corrected well-factorable level `θ` for `{2p + 1}`**
(candidate C1 of notes §66.1). Exactly `wellFactorableLevel_obligation θ` with the bound
`ε < θ` added: for every `0 < ε < θ` there is a split exponent `0 < μ < θ − ε` such that for every
`A > 0`, eventually in `x`, for every `z ⩽ x^{(θ−ε)/2}` and all coefficients `a`, `b` satisfying
`IwaniecCoeff` with lengths `⌈x^μ⌉` and `⌈x^{θ−ε−μ}⌉`,
`|bilinearRemainder x _ _ a b| ⩽ C·msLogWeightSum x/(log x)^A`.

**Not the Elliott–Halberstam form and not a fixed-class theorem.** It asks for arbitrary
coefficients at one split. It is true at `θ = 1/2` (Brief 112, WS2) and **open at `29/50`**; no
proof is known to us for the class `−2̄ (mod q)` (notes §58.2, §59.4, §66.2). -/
def wellFactorableLevelBounded_obligation (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < θ → ∃ μ : ℝ, 0 < μ ∧ μ < θ - ε ∧
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ z : ℝ, z ≤ (x : ℝ) ^ ((θ - ε) / 2) →
      ∀ a b : ℕ → ℝ, IwaniecCoeff z (splitM x μ) a → IwaniecCoeff z (splitN x θ ε μ) b →
        |bilinearRemainder x (splitM x μ) (splitN x θ ε μ) a b| ≤
          C * msLogWeightSum x / Real.log x ^ A

end PsiQ2
