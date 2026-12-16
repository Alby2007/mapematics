import Mathlib

-- @@MonoidHom.map_cyclic|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [h : IsCyclic G] (σ : G →* G), ∃ m, ∀ (g : G), σ g = g ^ m := by sorry

-- @@MonoidHom.map_cyclic|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [h : IsCyclic G] (σ : G →* G), ∃ m, ∀ (g : G), σ g = g ^ m := by sorry

-- @@MonoidHom.map_zpowers|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {N : Type*} [inst_1 : Group N] (f : G →* N) (x : G),
    Subgroup.map f (Subgroup.zpowers x) = Subgroup.zpowers (f x) := by sorry

-- @@Subgroup.coe_zpowers|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] (g : G), ↑(Subgroup.zpowers g) = Set.range fun x => g ^ x := by sorry

-- @@MonoidHom.map_zpowers|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {N : Type*} [inst_1 : Group N] (f : G →* N) (x : G),
    Subgroup.map f (Subgroup.zpowers x) = Subgroup.zpowers (f x) := by sorry

-- @@Subgroup.coe_zpowers|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (g : G), ↑(Subgroup.zpowers g) = Set.range fun x => g ^ x := by sorry

-- @@MonoidHom.mk'.congr_simp|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {G : Type*} [inst : DivisionMonoid G] [inst_1 : MulOneClass M] (f f_1 : M → G) (e_f : f = f_1)
    (map_mul : ∀ (a b : M), f (a * b) = f a * f b), MonoidHom.mk' f map_mul = MonoidHom.mk' f_1 ⋯ := by sorry

-- @@Prod.instGroup._proof_1|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {H : Type*} [inst : DivisionMonoid G] [inst_1 : Group H] (x : G × H), x⁻¹ * x = 1 := by sorry

-- @@MonoidHom.mk'.congr_simp|tc-group-to-monoid
example : ∀ {M : Type*} {G : Type*} [inst : Monoid G] [inst_1 : MulOneClass M] (f f_1 : M → G) (e_f : f = f_1)
    (map_mul : ∀ (a b : M), f (a * b) = f a * f b), MonoidHom.mk' f map_mul = MonoidHom.mk' f_1 ⋯ := by sorry

-- @@Prod.instGroup._proof_1|tc-group-to-monoid
example : ∀ {G : Type*} {H : Type*} [inst : Monoid G] [inst_1 : Group H] (x : G × H), x⁻¹ * x = 1 := by sorry

-- @@MulAction.IsPretransitive.of_orbit|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {X : Type*} [inst : DivisionMonoid G] [inst_1 : MulAction G X] {x₀ : X},
    (∀ (x : X), ∃ g, g • x₀ = x) → MulAction.IsPretransitive G X := by sorry

-- @@MulAction.Regular.isPretransitive_mulOpposite|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G], MulAction.IsPretransitive Gᵐᵒᵖ G := by sorry

-- @@MulAction.IsPretransitive.of_orbit|tc-group-to-monoid
example : ∀ {G : Type*} {X : Type*} [inst : Monoid G] [inst_1 : MulAction G X] {x₀ : X},
    (∀ (x : X), ∃ g, g • x₀ = x) → MulAction.IsPretransitive G X := by sorry

-- @@MulAction.Regular.isPretransitive_mulOpposite|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G], MulAction.IsPretransitive Gᵐᵒᵖ G := by sorry

-- @@MulAction.disjoint_image_image_iff|tc-group-to-divisionmonoid
example : ∀ {G : Type*} {α : Type*} [inst : DivisionMonoid G] [inst_1 : MulAction G α] {U V : Set α},
    Disjoint (Quotient.mk' '' U) (Quotient.mk' '' V) ↔ ∀ x ∈ U, ∀ (g : G), g • x ∉ V := by sorry
