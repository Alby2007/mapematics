import Mathlib
open Polynomial

-- pos1 proof attempt v3: degenerate-case analysis
example : ∀ {R : Type u_1} [inst : CommRing R] {p : Polynomial R} [NoZeroDivisors R],
    Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  intro R _ p hp hi h1
  rcases subsingleton_or_nontrivial R with hs | hn
  · exfalso
    have : p = 1 := Subsingleton.elim p 1
    rw [this] at hi
    exact not_irreducible_one hi
  · haveI leftc : IsLeftCancelMulZero R :=
      ⟨fun hne h => by
        have : _ = _ := h
        rw [← sub_eq_zero, ← mul_sub] at this
        rcases eq_zero_or_eq_zero_of_mul_eq_zero this with h0 | h0
        · exact absurd h0 hne
        · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain R := ⟨⟩
    exact Irreducible.isRoot_eq_bot_of_natDegree_ne_one hi h1
