import PsiQ2.Analytic.LargeSieve
import Mathlib.Analysis.Real.Pi.Bounds
import PsiQ2.SophieGermain.LowerBound.AnalyticObligations

/-!
# The large sieve and the obligation catalogue (Brief 50, WS4 item 3)

The single connection point between the track-independent theorem
`large_sieve_inequality_uniform` (`PsiQ2/Analytic/`) and the Chen route's
obligation catalogue.

**The relationship, machine-checked and stated precisely.** The canonical
`largeSieve_obligation` (Brief 48) targets the constant `N + Q²` — the
sharp-adjacent shape. The theorem proved in Brief 50 has the relaxed constant
`π N + Q²` (primary form `Q² + 2π⌊N/2⌋`), chosen in `docs/sg_large_sieve.md`
§2.3. So:

* `largeSieveUniform_obligation` is the amended obligation — exactly the
  audited relaxed shape — and `largeSieveUniform_holds` **proves it**: the
  obligation converts from a `Prop` to an inhabited theorem.
* `largeSieve_obligation_implies_uniform` shows the canonical obligation is
  strictly stronger: the machine-checked direction is canonical ⇒ amended.
  The converse does **not** follow by comparing constants, since `π N > N`. The
  canonical `N + Q²` form remains an **unproved** `Prop`, untouched.

**Why the amendment is by addition, not in place.** The audit planned to
amend `largeSieve_obligation` in place. That declaration's type and value are
pinned by the frozen fingerprints of Briefs 48 and 49, which `check.sh`
re-verifies; editing it would break those checks and the frozen-track
discipline. The amended obligation is therefore a new declaration, and the
frozen one is left bit-identical. The substance of the audit decision —
the relaxed shape is the faithful specification of downstream need — is
unchanged; only the mechanism differs. Recorded in `docs/sg_large_sieve.md`.
-/

namespace PsiQ2

/-- **The amended obligation**: the additive large sieve at the relaxed
uniform constant `π N + Q²`. The shape of `largeSieve_obligation` with the
constant replaced. -/
def largeSieveUniform_obligation : Prop :=
  ∀ N Q M : ℕ, 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
    (∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) →
      ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2
        ≤ (Real.pi * N + Q ^ 2 : ℝ) *
          ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2

/-- **The amended obligation is a theorem.** Unconditional. -/
theorem largeSieveUniform_holds : largeSieveUniform_obligation :=
  fun N Q M hN hQ a hs => large_sieve_inequality_uniform N Q M hN hQ a hs

/-- The canonical `N + Q²` obligation is strictly stronger than the amended
one: it implies it. -/
theorem largeSieve_obligation_implies_uniform :
    largeSieve_obligation → largeSieveUniform_obligation := by
  intro h N Q M hN hQ a hs
  have hcan := h N Q M hN hQ a hs
  have hA : 0 ≤ ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hN' : (N : ℝ) ≤ Real.pi * N := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [Real.pi_gt_three]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) + (Q : ℝ) ^ 2 ≤
    Real.pi * N + (Q : ℝ) ^ 2) hA)
  convert hcan using 4

end PsiQ2
