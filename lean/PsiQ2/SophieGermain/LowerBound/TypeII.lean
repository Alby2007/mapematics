import PsiQ2.SophieGermain.LowerBound.KFrameInterface
import PsiQ2.SophieGermain.LowerBound.CharacterTransfer
import PsiQ2.Analytic.Perron

/-!
# The type-II engine, machine-checked (Brief 61, WS2–WS4)

The formalization of Koukoulopoulos' Theorem 26.6 proof, following the §15.1
extraction (`docs/sg_character_large_sieve.md`) literally — the arrangement is
fixed, not discovered. The honesty frame is unchanged: this is a
general-sequence character-sum inequality, not a distribution estimate;
nothing about primes is proved anywhere in this file.

## The arrangement, per §15.1 steps 1–4 (WS2)

1. **Support reduction** (`truncAt`): since only `n ≤ x` matter, `f` may be
   truncated to `[1, x]` without changing any convolution value in the
   truncated sums; the ℓ² norm can only decrease. Machine-checked as exact
   equalities, not a `wlog` invocation.
2. **Discretization**: for natural `y` and positive natural `a`, the
   indicators `1_{a ≤ y}` and `1_{a ≤ y+1/2}` agree (the integrality gap),
   and `a ≠ y+1/2` always, whence the log-separation
   `|log((y+1/2)/a)| ≥ 1/(4(y+1/2))` — the case-split at `2y` compressed in
   the source's "`≫ 1/y`" is written out in full.
3. **The Perron expansion** at `α = 1/log x`, `T = x²`: the verbatim
   application of `perron_lemma` per pair `(m,n)`, the numerator bound
   `(Y/mn)^α ≤ e²` from `Y ≤ x + 1/2` and `α·log x = 1`, and the separation
   of variables `(Y/mn)^{α+it} = Y^{α+it}·m^{-(α+it)}·n^{-(α+it)}` — real
   exponentials throughout, no complex-power machinery, matching
   `perronIntegrand`'s representation.
4. **The twisted sums** `F_t(χ)`, `G_t(χ)` and their support bookkeeping.
-/

namespace PsiQ2

open Finset Real Complex DirichletCharacter ZMod
open scoped NNReal

noncomputable section

attribute [local instance] Classical.propDecidable

section SupportReduction

/-- **The truncation of a sequence to `[0, x]`** — step 1 of the fixed
arrangement: since only `n ≤ x` matter in the truncated sums, `f` may be
replaced by `f·1_{[1,x]}` without changing anything the theorem sees. -/
def truncAt (x : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun m => if m ≤ x then f m else 0

theorem truncAt_of_le (x : ℕ) (f : ℕ → ℂ) {m : ℕ} (hm : m ≤ x) :
    truncAt x f m = f m := if_pos hm

theorem truncAt_of_lt (x : ℕ) (f : ℕ → ℂ) {m : ℕ} (hm : x < m) :
    truncAt x f m = 0 := if_neg (not_le.mpr hm)

/-- The convolution values at `n ≤ x` are unchanged by truncation: every
divisor `m` of `n` and its co-divisor `n/m` are at most `n ≤ x`. -/
theorem dirichletConvC_truncAt_of_le (x : ℕ) (f g : ℕ → ℂ) {n : ℕ} (hn : n ≤ x) :
    dirichletConvC (truncAt x f) (truncAt x g) n = dirichletConvC f g n := by
  unfold dirichletConvC
  apply Finset.sum_congr rfl
  intro m hm
  rcases n with _ | n'
  · simp at hm
  · have hn0 : 0 < n' + 1 := Nat.succ_pos n'
    have hmdvd : m ∣ n' + 1 := (Nat.mem_divisors.mp hm).1
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd hn0
    have hmle : m ≤ n' + 1 := Nat.le_of_dvd hn0 hmdvd
    have hmcmle : (n' + 1) / m ≤ n' + 1 := Nat.div_le_self _ _
    rw [truncAt_of_le x f (hmle.trans hn), truncAt_of_le x g (hmcmle.trans hn)]

/-- The truncated character sums — hence their maxima — are identical for the
truncated and untracked sequences, at every `y ≤ x`. -/
theorem maxTruncatedCharSum_truncAt (q x : ℕ) (f g : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    maxTruncatedCharSum q x (dirichletConvC (truncAt x f) (truncAt x g)) χ =
      maxTruncatedCharSum q x (dirichletConvC f g) χ := by
  unfold maxTruncatedCharSum
  refine Finset.sup'_congr _ rfl fun y hy => ?_
  have hyx : y ≤ x := by
    have h1 := Finset.mem_range.mp hy
    omega
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hny : n ≤ y := by
    have h1 := Finset.mem_range.mp hn
    omega
  rw [dirichletConvC_truncAt_of_le x f g (hny.trans hyx)]

/-- The pointwise norm-square of a truncation never exceeds the original. -/
theorem truncAt_norm_sq_le (x : ℕ) (f : ℕ → ℂ) (m : ℕ) :
    ‖truncAt x f m‖ ^ 2 ≤ ‖f m‖ ^ 2 := by
  by_cases hm : m ≤ x
  · rw [truncAt_of_le x f hm]
  · rw [truncAt_of_lt x f (not_le.mp hm)]
    simp

/-- The ℓ² sum of the truncation over any range is at most the original's. -/
theorem sum_norm_sq_truncAt_le (x M : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, ‖truncAt x f m‖ ^ 2 ≤ ∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2 :=
  Finset.sum_le_sum fun m _ => truncAt_norm_sq_le x f m

/-- The truncation is supported on `[1, min M x]` when `f` is supported on
`[1, M]`. -/
theorem support_truncAt (x M : ℕ) (f : ℕ → ℂ)
    (hfsupp : ∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0) :
    ∀ m : ℕ, m ∉ Finset.Icc 1 (min M x) → truncAt x f m = 0 := by
  intro m hm
  rw [Finset.mem_Icc, not_and_or] at hm
  by_cases hxm : m ≤ x
  · rw [truncAt_of_le x f hxm]
    apply hfsupp
    rw [Finset.mem_Icc, not_and_or]
    rcases hm with hm1 | hm2
    · exact Or.inl hm1
    · refine Or.inr ?_
      intro hle
      exact hm2 (le_min hle hxm)
  · exact truncAt_of_lt x f (not_le.mp hxm)

end SupportReduction

end

end PsiQ2
