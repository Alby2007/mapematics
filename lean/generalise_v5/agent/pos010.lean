import Mathlib
open Polynomial

-- pos10: trivial R vacuous (f = 0 contradicts 0 < natDegree); nontrivial recovers IsDomain

theorem pos10_proof : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {𝓟 : Ideal R} {f : Polynomial R},
    f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by
  intro R _ hnzd 𝓟 f heis hprime hprim hdeg
  rcases subsingleton_or_nontrivial R with hs | hn
  · exfalso
    have : f = 0 := Subsingleton.elim f 0
    rw [this] at hdeg
    simp at hdeg
  · haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
      have h' : a * x = a * y := h
      have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 ha
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain R := ⟨⟩
    exact Polynomial.IsEisensteinAt.irreducible heis hprime hprim hdeg
