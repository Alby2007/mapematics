import Mathlib
open Polynomial

-- pos9: case split on S directly. Trivial S: hypothesis impossible (everything a unit).
-- Nontrivial S: NoZeroDivisors+Nontrivial recovers IsDomain (S is a ring — subtraction exists),
-- then the original applies for any CommRing R.

theorem pos9_proof : ∀ {R : Type u_1} [inst : CommRing R] {S : Type u_2} [inst_1 : CommRing S]
    [NoZeroDivisors S] {φ : R →+* S},
    Function.Injective ⇑φ → ∀ {f : Polynomial R}, f.IsPrimitive → Irreducible (Polynomial.map φ f) → Irreducible f := by
  intro R _ S _ hnzdS φ hinj f hf h_irr
  rcases subsingleton_or_nontrivial S with hs | hn
  · exfalso
    have h1 : Polynomial.map φ f = 1 := Subsingleton.elim _ _
    rw [h1] at h_irr
    exact h_irr.not_isUnit isUnit_one
  · haveI lc : IsLeftCancelMulZero S := ⟨fun {a} ha x y h => by
      have h' : a * x = a * y := h
      have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 ha
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero S := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain S := ⟨⟩
    exact hf.irreducible_of_irreducible_map_of_injective hinj h_irr
