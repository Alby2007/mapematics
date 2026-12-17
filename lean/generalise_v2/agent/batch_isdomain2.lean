import Mathlib

theorem pos000_chebyshev (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)] (n : ℕ) :
    (Polynomial.Chebyshev.U R ↑n).natDegree = n := by
  haveI : Nontrivial R := nontrivial_of_ne 2 0 (NeZero.ne (2 : R))
  haveI : IsDomain R := NoZeroDivisors.to_isDomain R
  exact Polynomial.Chebyshev.natDegree_U_natCast R n

theorem pos001_span {α : Type*} [CommSemiring α] [NoZeroDivisors α] {x y : α} :
    Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  rcases subsingleton_or_nontrivial α with h | h
  · constructor
    · intro _
      exact ⟨1, by simp [Subsingleton.elim x y]⟩
    · intro _
      apply Subsingleton.elim
  · haveI : IsDomain α := NoZeroDivisors.to_isDomain α
    exact Ideal.span_singleton_eq_span_singleton
