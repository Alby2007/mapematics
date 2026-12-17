import Mathlib
open Polynomial

-- pos22: original already at IsDomain-generality (Minpoly/Basic.lean section IsDomain).
-- Trivial A impossible (algebra into nontrivial B); nontrivial recovers IsDomain A.

theorem pos22_proof : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B]
    {x : B} [NoZeroDivisors A] [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by
  intro A B _ _ _ x hnzd hdb hx
  rcases subsingleton_or_nontrivial A with hs | hn
  · exfalso
    have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
    have hmap : algebraMap A B (1 : A) = algebraMap A B (0 : A) := by rw [h10]
    rw [map_one, map_zero] at hmap
    exact one_ne_zero hmap
  · haveI leftc : IsLeftCancelMulZero A := ⟨fun {a} ha x y h => by
      have h' : a * x = a * y := h
      have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 ha
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero A := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain A := ⟨⟩
    exact minpoly.irreducible hx
