import Mathlib

theorem pos001_span {α : Type*} [CommSemiring α] [NoZeroDivisors α] {x y : α} :
    Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by
  rcases subsingleton_or_nontrivial α with h | h
  · haveI := h
    constructor
    · intro _
      exact ⟨1, Subsingleton.elim _ _⟩
    · intro _
      apply Subsingleton.elim
  · haveI := h
    haveI : IsDomain α := NoZeroDivisors.to_isDomain α
    exact Ideal.span_singleton_eq_span_singleton
