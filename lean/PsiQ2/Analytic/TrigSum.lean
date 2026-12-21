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


/-! ## Differentiation — the termwise derivative package

The derivative of `x ↦ e(k x)` is `2πi k · e(k x)` — one-variable calculus
through the chain rule `HasDerivAt.cexp`, the linear inner map's derivative
being its complex slope. Everything downstream — the Parseval identity of
the derivative and the C¹ hypothesis of the Sobolev application — rests on
this section. Still zero arithmetic content.
-/

/-- The real-coercion inclusion is differentiable with derivative `1` —
the base case of the chain. -/
private theorem hasDerivAt_ofReal_cast (x : ℝ) :
    HasDerivAt (fun y : ℝ => (↑y : ℂ)) 1 x := by
  have h := ContinuousLinearMap.hasDerivAt Complex.ofRealCLM (x := x)
  have h1 : Complex.ofRealCLM 1 = 1 := by
    have : Complex.ofRealCLM (1 : ℝ) = ((1 : ℝ) : ℂ) := rfl
    rw [this]
    exact Complex.ofReal_one
  rw [h1] at h
  exact h

/-- The scaled circle exponential: `d/dx e(k x) = e(k x)·(2π i k)`, as a
`HasDerivAt` package. The derivative is written in the factored form the
termwise sum consumes. -/
theorem hasDerivAt_circleExp_scaled (k : ℝ) (x : ℝ) :
    HasDerivAt (fun y => circleExp (k * y))
      (circleExp (k * x) * ((↑(2 * Real.pi * k) : ℂ) * Complex.I)) x := by
  have hfun : (fun y => circleExp (k * y)) =
      (fun y : ℝ => Complex.exp ((↑(2 * Real.pi * k) : ℂ) * Complex.I * (↑y : ℂ))) := by
    funext y
    unfold circleExp
    congr 1
    push_cast
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ => (↑(2 * Real.pi * k) : ℂ) * Complex.I * (↑y : ℂ))
      ((↑(2 * Real.pi * k) : ℂ) * Complex.I * 1) x :=
    (hasDerivAt_ofReal_cast x).const_mul _
  have hexp := hlin.cexp
  rw [mul_one] at hexp
  have hpt : Complex.exp ((↑(2 * Real.pi * k) : ℂ) * Complex.I * (↑x : ℂ)) =
      circleExp (k * x) := by
    unfold circleExp
    congr 1
    push_cast
    ring
  rw [hpt] at hexp
  exact hexp

/-- Termwise differentiation of the trigonometric sum: the derivative is
the finite sum with coefficients `a n · 2π i n` — the exact form the
derivative-Parseval consumes. -/
theorem hasDerivAt_trigSum (a : ℕ → ℂ) (M N : ℕ) (x : ℝ) :
    HasDerivAt (trigSum a M N)
      (∑ n ∈ Finset.Ico M (M + N),
        a n * ((↑(2 * Real.pi * n) : ℂ) * Complex.I) * circleExp ((n : ℝ) * x)) x := by
  unfold trigSum
  apply HasDerivAt.fun_sum
  intro n hn
  have hsc := hasDerivAt_circleExp_scaled (n : ℝ) x
  have hterm := hsc.const_mul (a n)
  -- shape: a n * (circleExp(nx) * c) versus a n * c * circleExp(nx) — reassociate
  have hreshuffle : a n * (circleExp ((n : ℝ) * x) * ((↑(2 * Real.pi * n) : ℂ) * Complex.I)) =
      a n * ((↑(2 * Real.pi * n) : ℂ) * Complex.I) * circleExp ((n : ℝ) * x) := by ring
  rw [← hreshuffle]
  exact hterm

/-- The derivative is itself a trigonometric sum with modified
coefficients — the bridge to the Parseval evaluation of its energy. -/
theorem trigSum_deriv_eq_weighted (a : ℕ → ℂ) (M N : ℕ) :
    deriv (trigSum a M N) = fun x =>
      ∑ n ∈ Finset.Ico M (M + N),
        a n * ((↑(2 * Real.pi * n) : ℂ) * Complex.I) * circleExp ((n : ℝ) * x) := by
  funext x
  exact (hasDerivAt_trigSum a M N x).deriv

/-- Continuity of the trigonometric sum — finite sums of continuous
functions. -/
theorem continuous_trigSum (a : ℕ → ℂ) (M N : ℕ) :
    Continuous (trigSum a M N) := by
  unfold trigSum
  fun_prop

end PsiQ2
