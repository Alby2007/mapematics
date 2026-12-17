import Mathlib
open Polynomial

-- pos29: Eisenstein criterion — prime ideals are proper, impossible in the trivial ring (vacuous);
-- nontrivial case recovers IsDomain

theorem pos29_proof : ∀ {R : Type u_1} [inst : CommRing R] [NoZeroDivisors R] {f : Polynomial R} {P : Ideal R},
    P.IsPrime →
    f.leadingCoeff ∉ P →
    (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  intro R _ hnzd f P hP hlead hcoeff hdeg hconst hprim
  rcases subsingleton_or_nontrivial R with hs | hn
  · exfalso
    -- prime ideals are proper; in the trivial ring the unit ideal is everything
    have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
    have h1mem : (1 : R) ∈ P := by rw [h10]; exact P.zero_mem
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1mem)
  · haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
      have h' : a * x = a * y := h
      have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 ha
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain R := ⟨⟩
    exact Polynomial.irreducible_of_eisenstein_criterion hP hlead hcoeff hdeg hconst hprim
