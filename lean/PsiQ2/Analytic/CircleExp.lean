import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# The circle exponential

`circleExp x = exp(2πi x)`, the character of the circle group ℝ/ℤ, as the
foundational object of the additive large sieve construction.

**This module is infrastructure**: it contains zero arithmetic content —
no primes, no sieve, no distribution statement. Everything here is the
elementary algebra and one-variable calculus of a single oscillating
exponential. See `docs/sg_large_sieve.md` for the audit fixing these shapes.

The coercion shape matches the project's existing `largeSieve_obligation`:
the exponent is the real scalar `2πx` coerced to `ℂ`, multiplied by `I`.
-/

namespace PsiQ2

open Complex

/-- `e(x) = exp(2πi x)`, the circle exponential. Coercion shape fixed by the
audit (`docs/sg_large_sieve.md` §4.1): the real scalar `2πx` coerced, times `I`. -/
noncomputable def circleExp (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

/-- The key coercion identity: the exponent at `x` is `x` times the exponent
at `1`, as complex numbers. This is the shape in which the integer
periodicity of the exponential applies. -/
theorem circleExp_exponent_factor (x : ℝ) :
    (↑(2 * Real.pi * x) : ℂ) * Complex.I =
      (↑x) * (2 * ↑Real.pi * Complex.I) := by
  push_cast
  ring

/-- `e(x + y) = e(x)·e(y)` — the character property. -/
theorem circleExp_add (x y : ℝ) : circleExp (x + y) = circleExp x * circleExp y := by
  unfold circleExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem circleExp_zero : circleExp 0 = 1 := by
  simp [circleExp]

/-- The circle exponential lies on the unit circle — the modulus-one fact
everything downstream depends on for norm invariance. -/
theorem norm_circleExp (x : ℝ) : ‖circleExp x‖ = 1 := by
  unfold circleExp
  exact Complex.norm_exp_ofReal_mul_I _

/-- `e(n) = 1` for integer `n` — the arithmetic heart of circle periodicity,
through mathlib's integer periodicity of the exponential. -/
theorem circleExp_int (n : ℤ) : circleExp (↑n) = 1 := by
  unfold circleExp
  have hshape : (↑(2 * Real.pi * (↑n : ℝ)) : ℂ) * Complex.I =
      (↑n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hshape, Complex.exp_int_mul_two_pi_mul_I]

theorem circleExp_nat (n : ℕ) : circleExp (↑n) = 1 := by
  have h := circleExp_int (n : ℤ)
  simpa using h

theorem circleExp_one : circleExp 1 = 1 := by
  have h := circleExp_nat 1
  simpa using h

/-- The 1-periodicity, as a `Function.Periodic` fact — the exact shape the
circle integration of the large sieve assembly consumes. -/
theorem circleExp_periodic : Function.Periodic circleExp 1 := by
  intro x
  rw [circleExp_add, circleExp_one, mul_one]

/-- `e(k·1) = 1` transport: shifting the argument by an integer multiple of
the period leaves the value fixed — the pointwise form used when folding
translated sums. -/
theorem circleExp_add_int (x : ℝ) (k : ℤ) : circleExp (x + ↑k) = circleExp x := by
  rw [circleExp_add, circleExp_int, mul_one]

theorem circleExp_add_nat (x : ℝ) (k : ℕ) : circleExp (x + ↑k) = circleExp x := by
  rw [circleExp_add, circleExp_nat, mul_one]

/-- The inverse is the negated frequency — by uniqueness of inverses from
the addition law, no conjugation machinery needed. -/
theorem circleExp_neg (x : ℝ) : circleExp (-x) = (circleExp x)⁻¹ := by
  have h : circleExp x * circleExp (-x) = 1 := by
    rw [← circleExp_add]
    simp [circleExp_zero]
  exact eq_inv_of_mul_eq_one_right h

/-- Conjugation is negation of the frequency — for unit-modulus elements
the conjugate is the inverse, and the inverse is the negated frequency. -/
theorem conj_circleExp (x : ℝ) : starRingEnd ℂ (circleExp x) = circleExp (-x) := by
  rw [circleExp_neg]
  exact (Complex.inv_eq_conj (norm_circleExp x)).symm

/-- Integer-frequency scaling: `e(nx)` as a power — finite-algebra shape for
the trigonometric-sum manipulation. -/
theorem circleExp_nat_mul_eq_pow (n : ℕ) (x : ℝ) :
    circleExp (↑n * x) = circleExp x ^ n := by
  unfold circleExp
  have hshape : (↑(2 * Real.pi * (↑n * x)) : ℂ) * Complex.I =
      (↑n : ℂ) * ((↑(2 * Real.pi * x) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hshape, Complex.exp_nat_mul]

/-- The circle exponential is continuous — composition of continuous maps.
The C¹ hypotheses of the Sobolev application rest on this and on the
termwise differentiability of the finite sums. -/
@[fun_prop]
theorem continuous_circleExp : Continuous circleExp := by
  unfold circleExp
  fun_prop

end PsiQ2
