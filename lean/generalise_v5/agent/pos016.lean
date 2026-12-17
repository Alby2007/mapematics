import Mathlib

-- pos16 engagement record:
-- Analysis: original proof starts with `NeZero.of_faithfulSMul K R n` — needs R nontrivial
-- (in trivial R, n = 0 always, so the NeZero hypothesis-on-R fails internally).
-- The trivial-R case is NOT vacuous: NeZero constraint is on K not R. In a trivial K-algebra,
-- every element is annihilated by every polynomial, so minpoly K μ = 1 (monic generator of ⊤),
-- while cyclotomic 1 K = X - 1 ≠ 1 — the statement appears FALSE in the trivial ring.
-- But: formalizing the refutation requires hand-building Algebra K (trivial ring) instances
-- and computing minpoly there — instance plumbing beyond window scope.
-- PROBE: does the proof close assuming Nontrivial R? If yes, the gap is exactly triviality.

theorem pos16_nontrivial_case {K : Type u_2} [Field K] {R : Type u_3} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] {μ : R} {n : ℕ} [Algebra K R]
    (hμ : IsPrimitiveRoot μ n) (hirr : Irreducible (Polynomial.cyclotomic n K)) [NeZero (n : K)] :
    Polynomial.cyclotomic n K = minpoly K μ := by
  haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
    have h' : a * x = a * y := h
    have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
    · exact absurd h0 ha
    · exact sub_eq_zero.mp h0⟩
  haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
  haveI : IsDomain R := ⟨⟩
  exact IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible hμ hirr
