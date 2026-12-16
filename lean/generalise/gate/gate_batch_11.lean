import Mathlib

-- @@MulAction.image_inter_image_iff|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {α : Type*} [inst : DivisionMonoid G] [inst_1 : MulAction G α] (U V : Set α),
    Quotient.mk' '' U ∩ Quotient.mk' '' V = ∅ ↔ ∀ x ∈ U, ∀ (g : G), g • x ∉ V := by sorry

-- @@MulAction.disjoint_image_image_iff|tc-group-to-monoid
example : ∀ {G : Type*} {α : Type*} [inst : Monoid G] [inst_1 : MulAction G α] {U V : Set α},
    Disjoint (Quotient.mk' '' U) (Quotient.mk' '' V) ↔ ∀ x ∈ U, ∀ (g : G), g • x ∉ V := by sorry

-- @@MulAction.image_inter_image_iff|tc-group-to-monoid
example : ∀ {G : Type*} {α : Type*} [inst : Monoid G] [inst_1 : MulAction G α] (U V : Set α),
    Quotient.mk' '' U ∩ Quotient.mk' '' V = ∅ ↔ ∀ x ∈ U, ∀ (g : G), g • x ∉ V := by sorry

-- @@Prod.instCommGroup._proof_1|tc-commgroup-to-group
example : ∀ {G : Type*} {H : Type*} [inst : Group G] [inst_1 : CommGroup H] (g₁ : G) (h₁ : H) (fst : G) (snd : H),
    (g₁, h₁) * (fst, snd) = (fst, snd) * (g₁, h₁) := by sorry

-- @@Prod.instCommGroup._proof_2|tc-commgroup-to-group
example : ∀ {G : Type*} {H : Type*} [inst : Group G] [inst_1 : CommGroup H] (x x_1 : G × H), x * x_1 = x_1 * x := by sorry

-- @@SemidirectProduct.card|tc-group-to-divisionmonoid
example : ∀ {N : Type*} {G : Type*} [inst : DivisionMonoid N] [inst_1 : Group G] {φ : G →* MulAut N},
    Nat.card (N ⋊[φ] G) = Nat.card N * Nat.card G := by sorry

-- @@SemidirectProduct.casesOn|tc-group-to-divisionmonoid
example : {N : Type*} →
    {G : Type*} →
      [inst : DivisionMonoid N] →
        [inst_1 : Group G] →
          {φ : G →* MulAut N} →
            {motive : N ⋊[φ] G → Sort u} → (t : N ⋊[φ] G) → ((left : N) → (right : G) → motive ⟨left, right⟩) → motive t := by sorry

-- @@SemidirectProduct.card|tc-group-to-monoid
example : ∀ {N : Type*} {G : Type*} [inst : Monoid N] [inst_1 : Group G] {φ : G →* MulAut N},
    Nat.card (N ⋊[φ] G) = Nat.card N * Nat.card G := by sorry

-- @@SemidirectProduct.casesOn|tc-group-to-monoid
example : {N : Type*} →
    {G : Type*} →
      [inst : Monoid N] →
        [inst_1 : Group G] →
          {φ : G →* MulAut N} →
            {motive : N ⋊[φ] G → Sort u} → (t : N ⋊[φ] G) → ((left : N) → (right : G) → motive ⟨left, right⟩) → motive t := by sorry

-- @@Subgroup.card_comap_dvd_of_injective|tc-group-to-divisionmonoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : DivisionMonoid H] (K : Subgroup H) (f : α →* H),
    Function.Injective ⇑f → Nat.card ↥(Subgroup.comap f K) ∣ Nat.card ↥K := by sorry

-- @@Subgroup.card_dvd_of_injective|tc-group-to-divisionmonoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : DivisionMonoid H] (f : α →* H),
    Function.Injective ⇑f → Nat.card α ∣ Nat.card H := by sorry

-- @@Subgroup.card_comap_dvd_of_injective|tc-group-to-monoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : Monoid H] (K : Subgroup H) (f : α →* H),
    Function.Injective ⇑f → Nat.card ↥(Subgroup.comap f K) ∣ Nat.card ↥K := by sorry

-- @@Subgroup.card_dvd_of_injective|tc-group-to-monoid
example : ∀ {α : Type*} [inst : Group α] {H : Type*} [inst_1 : Monoid H] (f : α →* H),
    Function.Injective ⇑f → Nat.card α ∣ Nat.card H := by sorry

-- @@Subgroup.center_eq_iInf|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {s : Set G},
    Subgroup.closure s = ⊤ → Subgroup.center G = ⨅ g ∈ s, Subgroup.centralizer {g} := by sorry

-- @@Subgroup.center_eq_infi'|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {s : Set G},
    Subgroup.closure s = ⊤ → Subgroup.center G = ⨅ g, Subgroup.centralizer {↑g} := by sorry
