import Mathlib

-- pos000: assemble IsDomain from NoZeroDivisors + nontriviality-from-NeZero-2
theorem pos000_chebyshev (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ) :
    (Polynomial.Chebyshev.U R ↑n).natDegree = n := by
  have hnt : Nontrivial R := ⟨2, 0, NeZero.ne (2 : R)⟩
  haveI := hnt
  have hid : IsDomain R := { }
  haveI := hid
  exact Polynomial.Chebyshev.natDegree_U_natCast R n

-- pos001: trivial/nontrivial case split
theorem pos001_span {α : Type*} [CommSemiring α] [NoZeroDivisors α] {x y : α} :
    Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  by_cases hnt : Nontrivial α
  · haveI := hnt
    have hid : IsDomain α := { }
    haveI := hid
    exact Ideal.span_singleton_eq_span_singleton
  · -- trivial ring: everything is zero, both sides trivially true
    push_neg at hnt
    exact?
