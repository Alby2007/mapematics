import PsiQ2.Analytic.CircleExp
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic

/-!
# Trigonometric sums over windows

The finite sum `trigSum a M N x = Σ_{n ∈ Ico M (M+N)} a n · e(n x)` with its
algebra: the double-sum expansion of the squared norm and the
integer-centering theorem with its four named conclusions.

**This module is infrastructure**: finite algebra over the circle group —
no primes, no sieve, no distribution content anywhere. The statement shapes
are fixed by the audit `docs/sg_large_sieve.md` §4.2 items 2–3.

The integer-centering theorem is the load-bearing piece of architecture the
spec mandates: the centering frequency `m₀ = M + N/2` (natural division) is
an **integer**, which is exactly what makes the translated sum a genuine
function on the circle — the periodicity conclusion consumes
`circleExp_int` at the integer frequency differences. A half-integer center
would not be a circle function at all.
-/

namespace PsiQ2

open Complex Finset

/-- The trigonometric sum over the window `Ico M (M+N)`, in the exact shape
of the project's `largeSieve_obligation`. -/
noncomputable def trigSum (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), a n * circleExp ((n : ℝ) * x)

/-- The double-sum expansion of `S · conj S` — the complex-valued square
whose integral is the Parseval identity. Frequency differences appear as
integers, which is what orthogonality consumes. -/
theorem trigSum_mul_conj (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    trigSum a M N x * (starRingEnd ℂ) (trigSum a M N x) =
      ∑ n ∈ Finset.Ico M (M + N), ∑ m ∈ Finset.Ico M (M + N),
        a n * (starRingEnd ℂ) (a m) *
          circleExp (((n - m : ℤ) : ℝ) * x) := by
  unfold trigSum
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul, conj_circleExp]
  -- per-term algebra: the frequency difference regroups
  have hfreq : circleExp ((n : ℝ) * x) * circleExp (-((m : ℝ) * x)) =
      circleExp (((n - m : ℤ) : ℝ) * x) := by
    rw [← circleExp_add]
    congr 1
    push_cast
    ring
  calc a n * circleExp ((n : ℝ) * x) *
        ((starRingEnd ℂ) (a m) * circleExp (-(↑m * x)))
      = a n * (starRingEnd ℂ) (a m) *
          (circleExp ((n : ℝ) * x) * circleExp (-(↑m * x))) := by ring
    _ = a n * (starRingEnd ℂ) (a m) * circleExp (((n - m : ℤ) : ℝ) * x) := by
        rw [hfreq]

/-- The centering frequency: the natural-division midpoint of the window —
an integer, which is the entire point. -/
def centerFreq (M N : ℕ) : ℕ := M + N / 2

/-- The exact frequency deviation bound: every frequency of the window lies
within `N/2` (natural division) of the center — the exact floor form the
audit fixed. -/
theorem centerFreq_deviation {M N n : ℕ} (hn : n ∈ Finset.Ico M (M + N)) :
    |(n : ℤ) - centerFreq M N| ≤ (N / 2 : ℤ) := by
  have hlo : M ≤ n := (Finset.mem_Ico.mp hn).1
  have hhi : n < M + N := (Finset.mem_Ico.mp hn).2
  unfold centerFreq
  rw [abs_le]
  constructor <;> omega

/-- The translated sum: the centering frequency extracted, frequencies now
integers relative to the center. This is the genuine circle function. -/
noncomputable def translatedTrigSum (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), a n *
    circleExp (((n - centerFreq M N : ℤ) : ℝ) * x)

/-- The centering theorem, conclusion (i): the factorization
`S x = e(m₀ x) · T x`. -/
theorem trigSum_centering_factor (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    trigSum a M N x =
      circleExp ((centerFreq M N : ℝ) * x) * translatedTrigSum a M N x := by
  unfold trigSum translatedTrigSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hsplit : circleExp ((n : ℝ) * x) =
      circleExp ((centerFreq M N : ℝ) * x) *
        circleExp (((n - centerFreq M N : ℤ) : ℝ) * x) := by
    rw [← circleExp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  ring

/-- Conclusion (ii): norm invariance — translation by a unit-modulus phase
does not change the pointwise norm. -/
theorem norm_trigSum_eq_translated (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    ‖trigSum a M N x‖ = ‖translatedTrigSum a M N x‖ := by
  rw [trigSum_centering_factor, norm_mul, norm_circleExp, one_mul]

/-- Conclusion (iii): the translated sum is a genuine function on the
circle — 1-periodic. The integer-center hypothesis is consumed exactly
here: the frequency differences are integers, so the per-term phase factors
are all `1` by `circleExp_int`. -/
theorem translatedTrigSum_periodic (a : ℕ → ℂ) (M N : ℕ) :
    Function.Periodic (translatedTrigSum a M N) 1 := by
  intro x
  unfold translatedTrigSum
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  set k := (n : ℤ) - centerFreq M N with hk
  have hfreq : ((k : ℝ) * (x + 1)) = (k : ℝ) * x + (k : ℝ) := by ring
  rw [hfreq, circleExp_add]
  have hper : circleExp (k : ℝ) = 1 := circleExp_int k
  rw [hper, mul_one]

/-- The pointwise squared norm is periodic — the exact periodicity the
Gallagher application of the midpoint Sobolev inequality consumes. -/
theorem normsq_translated_periodic (a : ℕ → ℂ) (M N : ℕ) :
    Function.Periodic (fun x => ‖translatedTrigSum a M N x‖ ^ 2) 1 := by
  intro x
  have h := translatedTrigSum_periodic a M N x
  simp only []
  rw [h]

/-- The squared modulus of the translated sum equals that of the original —
the circle integrand can be either, per convenience. -/
theorem normsq_trigSum_eq_translated (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    ‖trigSum a M N x‖ ^ 2 = ‖translatedTrigSum a M N x‖ ^ 2 := by
  rw [norm_trigSum_eq_translated]

end PsiQ2
