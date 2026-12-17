import Mathlib

-- pos000: Chebyshev natDegree_U — NeZero 2 gives nontriviality, then to_isDomain.
theorem pos000_chebyshev (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℕ) :
    (Polynomial.Chebyshev.U R ↑n).natDegree = n := by
  haveI : Nontrivial R := nontrivial_of_ne 2 0 (NeZero.ne (2 : R))
  haveI : IsDomain R := NoZeroDivisors.to_isDomain
  exact Polynomial.Chebyshev.natDegree_U_natCast R n

-- pos001: span_singleton — case split on trivial/nontrivial.
theorem pos001_span {α : Type*} [CommSemiring α] [NoZeroDivisors α] {x y : α} :
    Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  rcases subsingleton_or_nontrivial α with h | h
  · -- trivial ring: one ideal, everything associated
    constructor
    · intro _
      exact ⟨1, by simp⟩
    · intro _
      apply Subsingleton.elim
  · haveI : IsDomain α := NoZeroDivisors.to_isDomain
    exact Ideal.span_singleton_eq_span_singleton
