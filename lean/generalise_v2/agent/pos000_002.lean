import Mathlib

-- position 0 attempt: v2-0212 Chebyshev natDegree_U
theorem pos000_chebyshev (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ) :
    (Polynomial.Chebyshev.U R ↑n).natDegree = n := by
  exact?

-- position 1 attempt: v2-0032 span_singleton
theorem pos001_span {α : Type*} [CommSemiring α] [NoZeroDivisors α] {x y : α} :
    Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  exact?

-- position 2 attempt: v2-0285 divisibility (integer fact cast)
theorem pos002_dvd {R : Type*} [CommRing R] (n : ℤ) : 3 ∣ (↑n + 2) * (↑n + 1) * ↑n := by
  exact?
