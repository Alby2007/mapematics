import Mathlib

-- @@IsKleinFour.card_four'|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [inst_1 : Fintype G] [IsKleinFour G], Fintype.card G = 4 := by sorry

-- @@IsKleinFour.casesOn|tc-group-to-monoid
example : {G : Type*} →
    [inst : Monoid G] →
      {motive : IsKleinFour G → Sort u} →
        (t : IsKleinFour G) →
          ((card_four : Nat.card G = 4) → (exponent_two : Monoid.exponent G = 2) → motive ⋯) → motive t := by sorry

-- @@IsSimpleGroup.casesOn|tc-group-to-divisionmonoid
example : {G : Type*} →
    [inst : DivisionMonoid G] →
      {motive : IsSimpleGroup G → Sort u} →
        (t : IsSimpleGroup G) →
          ([toNontrivial : Nontrivial G] →
              (eq_bot_or_eq_top_of_normal : ∀ (H : Subgroup G) [H.Normal], H = ⊥ ∨ H = ⊤) → motive ⋯) →
            motive t := by sorry

-- @@IsSimpleGroup.isSimpleGroup_of_surjective|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {H : Type*} [inst_1 : Group H] [IsSimpleGroup G] [Nontrivial H] (f : G →* H),
    Function.Surjective ⇑f → IsSimpleGroup H := by sorry

-- @@IsSimpleGroup.casesOn|tc-group-to-monoid
example : {G : Type*} →
    [inst : Monoid G] →
      {motive : IsSimpleGroup G → Sort u} →
        (t : IsSimpleGroup G) →
          ([toNontrivial : Nontrivial G] →
              (eq_bot_or_eq_top_of_normal : ∀ (H : Subgroup G) [H.Normal], H = ⊥ ∨ H = ⊤) → motive ⋯) →
            motive t := by sorry

-- @@IsSimpleGroup.isSimpleGroup_of_surjective|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {H : Type*} [inst_1 : Group H] [IsSimpleGroup G] [Nontrivial H] (f : G →* H),
    Function.Surjective ⇑f → IsSimpleGroup H := by sorry

-- @@IsSimpleGroup.instIsSimpleOrderSubgroup|tc-commgroup-to-group
example : ∀ {C : Type*} [inst : Group C] [IsSimpleGroup C], IsSimpleOrder (Subgroup C) := by sorry

-- @@MonoidHom.closure_preimage_le|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {N : Type*} [inst_1 : Group N] (f : G →* N) (s : Set N),
    Subgroup.closure (⇑f ⁻¹' s) ≤ Subgroup.comap f (Subgroup.closure s) := by sorry

-- @@MonoidHom.map_closure|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {N : Type*} [inst_1 : Group N] (f : G →* N) (s : Set G),
    Subgroup.map f (Subgroup.closure s) = Subgroup.closure (⇑f '' s) := by sorry

-- @@MonoidHom.closure_preimage_le|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {N : Type*} [inst_1 : Group N] (f : G →* N) (s : Set N),
    Subgroup.closure (⇑f ⁻¹' s) ≤ Subgroup.comap f (Subgroup.closure s) := by sorry

-- @@MonoidHom.map_closure|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {N : Type*} [inst_1 : Group N] (f : G →* N) (s : Set G),
    Subgroup.map f (Subgroup.closure s) = Subgroup.closure (⇑f '' s) := by sorry

-- @@MonoidHom.fiberEquiv.eq_1|tc-group-to-divisionmonoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : DivisionMonoid H] (f : α →* H) (a b : α),
    f.fiberEquiv a b = (f.fiberEquivKer a).trans (f.fiberEquivKer b).symm := by sorry

-- @@MonoidHom.fiberEquivKer._proof_1|tc-group-to-divisionmonoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : DivisionMonoid H] (f : α →* H) (a x : α),
    x ∈ ⇑f ⁻¹' {f a} ↔ x ∈ a • ↑f.ker := by sorry

-- @@MonoidHom.fiberEquiv.eq_1|tc-group-to-monoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : Monoid H] (f : α →* H) (a b : α),
    f.fiberEquiv a b = (f.fiberEquivKer a).trans (f.fiberEquivKer b).symm := by sorry

-- @@MonoidHom.fiberEquivKer._proof_1|tc-group-to-monoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : Monoid H] (f : α →* H) (a x : α),
    x ∈ ⇑f ⁻¹' {f a} ↔ x ∈ a • ↑f.ker := by sorry
