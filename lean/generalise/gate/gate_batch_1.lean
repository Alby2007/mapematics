import Mathlib

-- @@AddMonoid.IsTorsion.module_of_finite|tc-finite-drop
example : ∀ (R : Type*) (M : Type*) [inst : AddCommMonoid M] [inst_1 : Ring R] [_root_.Module R M],
    IsAddTorsion M := by sorry

-- @@AddGroup.exponent_dvd_card|tc-fintype-drop
example : ∀ {G : Type*} [inst : AddGroup G], AddMonoid.exponent G ∣ Fintype.card G := by sorry

-- @@AddMonoid.exponent_eq_max'_addOrderOf._proof_1|tc-fintype-drop
example : ∀ {G : Type*} [inst : AddCancelCommMonoid G], 1 ∈ Finset.image addOrderOf Finset.univ := by sorry

-- @@AddGroup.primeFactors_exponent_eq_primeFactors_card|tc-finite-drop
example : ∀ (G : Type*) [inst : AddGroup G], (AddMonoid.exponent G).primeFactors = (Nat.card G).primeFactors := by sorry

-- @@Group.primeFactors_exponent_eq_primeFactors_card|tc-finite-drop
example : ∀ (G : Type*) [inst : Group G], (Monoid.exponent G).primeFactors = (Nat.card G).primeFactors := by sorry

-- @@AddLeftCancelMonoid.addGroupOfFinite._proof_5|tc-finite-drop
example : ∀ {G : Type*} [inst : AddLeftCancelMonoid G] (x : G), (addOrderOf x - 1) • x + x = 0 := by sorry

-- @@AddLeftCancelMonoid.addGroupOfFinite.eq_1|tc-finite-drop
example : ∀ {G : Type*} [inst : AddLeftCancelMonoid G],
    AddLeftCancelMonoid.addGroupOfFinite =
      { toAddMonoid := inst.toAddMonoid, neg := fun x => (addOrderOf x - 1) • x, sub := SubNegMonoid.sub',
        zsmul := zsmulRec, sub_eq_add_neg := ⋯, zsmul_zero' := ⋯, zsmul_succ' := ⋯, zsmul_neg' := ⋯, neg_add_cancel := ⋯ } := by sorry

-- @@AddMonoid.ExponentExists.of_finite|tc-finite-drop
example : ∀ {G : Type*} [inst : AddLeftCancelMonoid G], AddMonoid.ExponentExists G := by sorry

-- @@AddMonoid.exponent_ne_zero_of_finite|tc-finite-drop
example : ∀ {G : Type*} [inst : AddLeftCancelMonoid G], AddMonoid.exponent G ≠ 0 := by sorry

-- @@AddMonoid.fg_of_finite|tc-finite-drop
example : ∀ {M : Type*} [inst : AddMonoid M], AddMonoid.FG M := by sorry

-- @@Monoid.fg_of_finite|tc-finite-drop
example : ∀ {M : Type*} [inst : Monoid M], Monoid.FG M := by sorry

-- @@AddMonoidHom.card_fiber_eq_of_mem_range|tc-fintype-drop
example : ∀ {G : Type*} {M : Type*} {F : Type*} [inst : AddGroup G] [inst_2 : AddMonoid M]
    [inst_3 : DecidableEq M] [inst_4 : FunLike F G M] [AddMonoidHomClass F G M] (f : F) {x y : M},
    x ∈ Set.range ⇑f → y ∈ Set.range ⇑f → {g | f g = x}.card = {g | f g = y}.card := by sorry

-- @@MonoidHom.card_fiber_eq_of_mem_range|tc-fintype-drop
example : ∀ {G : Type*} {M : Type*} {F : Type*} [inst : Group G] [inst_2 : Monoid M]
    [inst_3 : DecidableEq M] [inst_4 : FunLike F G M] [MonoidHomClass F G M] (f : F) {x y : M},
    x ∈ Set.range ⇑f → y ∈ Set.range ⇑f → {g | f g = x}.card = {g | f g = y}.card := by sorry

-- @@AddMonoidHom.surjective_of_card_ker_le_div|tc-finite-drop
example : ∀ {G : Type*} {M : Type*} [inst : AddGroup G] [inst_1 : AddGroup M] [Finite M] (f : G →+ M),
    Nat.card ↥f.ker ≤ Nat.card G / Nat.card M → Function.Surjective ⇑f := by sorry

-- @@AddSubgroup.finiteIndex_of_finite|tc-finite-drop
example : ∀ {G : Type*} [inst : AddGroup G] {H : AddSubgroup G}, H.FiniteIndex := by sorry
