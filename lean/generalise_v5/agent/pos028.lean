import Mathlib
open Polynomial

-- pos28: trivial T forces S trivial via the module axioms (1 . s = s = 0 . s = 0),
-- contradicting IsDomain S; nontrivial T recovers IsDomain.

theorem pos28_proof : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S]
    [inst_3 : IsDomain S] [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T),
    a ≠ 0 → (a • p).aroots S = p.aroots S := by
  intro S T _ hnzdT _ _ _ _ a p ha
  rcases subsingleton_or_nontrivial T with hs | hn
  · exfalso
    have h10 : (1 : T) = 0 := Subsingleton.elim 1 0
    have hmap : algebraMap T S (1 : T) = algebraMap T S (0 : T) := by rw [h10]
    rw [map_one, map_zero] at hmap
    exact one_ne_zero hmap
  · haveI leftc : IsLeftCancelMulZero T := ⟨fun {b} hb x y h => by
      have h' : b * x = b * y := h
      have hmul : b * (x - y) = 0 := by rw [mul_sub, h', sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact absurd h0 hb
      · exact sub_eq_zero.mp h0⟩
    haveI : IsCancelMulZero T := IsLeftCancelMulZero.to_isCancelMulZero
    haveI : IsDomain T := ⟨⟩
    exact Polynomial.aroots_smul_of_ne_zero p ha
