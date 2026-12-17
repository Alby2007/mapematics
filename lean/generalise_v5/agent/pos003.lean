import Mathlib
open Polynomial

-- pos3: not_isRoot weakened isdomain -> nozerodivisors
-- trivial ring: no irreducibles (p = 1); nontrivial: IsDomain construction from pos2

theorem pos3_proof : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
    Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by
  intro R _ p hnzd hi h1 x hroot
  rcases subsingleton_or_nontrivial R with hs | hn
  · have hp1 : p = 1 := Subsingleton.elim p 1
    rw [hp1] at hi
    exact not_irreducible_one hi
  · haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
      have h' : a * x = a * y := h
      have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 ha
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain R := ⟨⟩
    exact Irreducible.not_isRoot_of_natDegree_ne_one hi h1 hroot
