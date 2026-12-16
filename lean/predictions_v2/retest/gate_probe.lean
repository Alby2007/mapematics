import Mathlib
open Polynomial in
-- candidate AddCommGroup.equiv_directSum_zmod_of_finite|tc-finite-drop
example : ∀ (G : Type*) [inst : AddCommGroup G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by sorry

-- candidate CommGroup.equiv_free_prod_prod_multiplicative_zmod|tc-commgr
example : ∀ (G : Type*) [inst : Group G] [hG : Group.FG G],
  ∃ ι j x x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)),
      ∃ e, Nonempty (G ≃* (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by sorry

-- candidate DoubleCoset.Quotient|tc-group-to-divisionmonoid
example : {G : Type*} → [DivisionMonoid G] → Set G → Set G → Type* := by sorry

-- candidate DoubleCoset.Quotient|tc-group-to-monoid
example : {G : Type*} → [Monoid G] → Set G → Set G → Type* := by sorry
