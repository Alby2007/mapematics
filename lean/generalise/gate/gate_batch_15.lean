import Mathlib

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Dihedral.0.DihedralGroup.center_eq_bot_of_odd_ne_one._simp_1_2|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {z : G}, (z ∈ Subgroup.center G) = ∀ (g : G), g * z = z * g := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Dihedral.0.DihedralGroup.center_eq_bot_of_odd_ne_one._simp_1_1|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] (H : Subgroup G), (H = ⊥) = ∀ x ∈ H, x = 1 := by sorry

-- @@_private.Mathlib.GroupTheory.SpecificGroups.Dihedral.0.DihedralGroup.center_eq_bot_of_odd_ne_one._simp_1_2|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {z : G}, (z ∈ Subgroup.center G) = ∀ (g : G), g * z = z * g := by sorry

-- @@const_div_involutive._simp_2|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G] (a : G), (Function.Involutive fun x => a / x) = True := by sorry

-- @@const_div_involutive|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G] (a : G), Function.Involutive fun x => a / x := by sorry

-- @@exists_prime_addOrderOf_dvd_card'|tc-finite-drop
example : ∀ {G : Type*} [inst : AddGroup G] (p : ℕ) [hp : Fact (Nat.Prime p)],
    p ∣ Nat.card G → ∃ x, addOrderOf x = p := by sorry

-- @@exists_prime_orderOf_dvd_card'|tc-finite-drop
example : ∀ {G : Type*} [inst : Group G] (p : ℕ) [hp : Fact (Nat.Prime p)], p ∣ Nat.card G → ∃ x, orderOf x = p := by sorry

-- @@smul_div'|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {A : Type*} [inst : Monoid M] [inst_1 : DivisionMonoid A] [inst_2 : MulDistribMulAction M A] (r : M)
    (x y : A), r • (x / y) = r • x / r • y := by sorry

-- @@smul_inv'|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {A : Type*} [inst : Monoid M] [inst_1 : DivisionMonoid A] [inst_2 : MulDistribMulAction M A] (r : M) (x : A),
    r • x⁻¹ = (r • x)⁻¹ := by sorry

-- @@smul_div'|tc-group-to-monoid
example : ∀ {M : Type*} {A : Type*} [inst : Monoid M] [inst_1 : Monoid A] [inst_2 : MulDistribMulAction M A] (r : M)
    (x y : A), r • (x / y) = r • x / r • y := by sorry

-- @@smul_inv'|tc-group-to-monoid
example : ∀ {M : Type*} {A : Type*} [inst : Monoid M] [inst_1 : Monoid A] [inst_2 : MulDistribMulAction M A] (r : M) (x : A),
    r • x⁻¹ = (r • x)⁻¹ := by sorry

-- @@zpowersEquivZPowers.congr_simp|tc-finite-drop
example : ∀ {G : Type*} [inst : Group G] {x y : G} (h : orderOf x = orderOf y),
    zpowersEquivZPowers h = zpowersEquivZPowers h := by sorry

-- @@Associated.roots_eq|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [inst_1 : IsDomain R] {p q : Polynomial R}, Associated p q → p.roots = q.roots := by sorry

-- @@Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [inst_1 : IsDomain R] {p : Polynomial R},
    p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by sorry

-- @@Associated.roots_eq|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p q : Polynomial R}, Associated p q → p.roots = q.roots := by sorry
