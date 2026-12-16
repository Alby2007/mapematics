import Mathlib

-- @@IsPGroup.exists_le_sylow|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type*} [inst : DivisionMonoid G] {P : Subgroup G}, IsPGroup p ↥P → ∃ Q, P ≤ ↑Q := by sorry

-- @@Group.card_dvd_prod_orderOf|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] [inst_1 : Fintype G], Nat.card G ∣ ∏ g, orderOf g := by sorry

-- @@IsPGroup.exists_le_sylow|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type*} [inst : Monoid G] {P : Subgroup G}, IsPGroup p ↥P → ∃ Q, P ≤ ↑Q := by sorry

-- @@Group.card_dvd_prod_orderOf|tc-fintype-drop
example : ∀ (G : Type*) [inst : Group G], Nat.card G ∣ ∏ g, orderOf g := by sorry

-- @@Group.exponent_dvd_card|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [inst_1 : Fintype G], Monoid.exponent G ∣ Fintype.card G := by sorry

-- @@Group.exponent_dvd_iff_forall_zpow_eq_one|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] {n : ℤ}, ↑(Monoid.exponent G) ∣ n ↔ ∀ (g : G), g ^ n = 1 := by sorry

-- @@Group.exponent_dvd_card|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [inst_1 : Fintype G], Monoid.exponent G ∣ Fintype.card G := by sorry

-- @@Group.exponent_dvd_iff_forall_zpow_eq_one|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] {n : ℤ}, ↑(Monoid.exponent G) ∣ n ↔ ∀ (g : G), g ^ n = 1 := by sorry

-- @@Group.isCyclic_of_coprime_card_ker|tc-commgroup-to-group
example : ∀ {M : Type*} {N : Type*} [inst : Group M] [inst_1 : Group N] (f : M →* N),
    (Nat.card ↥f.ker).Coprime (Nat.card N) → ∀ [IsCyclic ↥f.ker] [hN : IsCyclic N], Function.Surjective ⇑f → IsCyclic M := by sorry

-- @@Group.isCyclic_of_coprime_card_range_card_ker|tc-commgroup-to-group
example : ∀ {M : Type*} {N : Type*} [inst : Group M] [inst_1 : Group N] (f : M →* N),
    (Nat.card ↥f.ker).Coprime (Nat.card ↥f.range) → ∀ [IsCyclic ↥f.ker] [IsCyclic ↥f.range], IsCyclic M := by sorry

-- @@Group.isCyclic_of_coprime_card_ker|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {N : Type*} [inst : CommGroup M] [inst_1 : DivisionMonoid N] (f : M →* N),
    (Nat.card ↥f.ker).Coprime (Nat.card N) → ∀ [IsCyclic ↥f.ker] [hN : IsCyclic N], Function.Surjective ⇑f → IsCyclic M := by sorry

-- @@Group.isCyclic_of_coprime_card_range_card_ker|tc-group-to-divisionmonoid
example : ∀ {M : Type*} {N : Type*} [inst : CommGroup M] [inst_1 : DivisionMonoid N] (f : M →* N),
    (Nat.card ↥f.ker).Coprime (Nat.card ↥f.range) → ∀ [IsCyclic ↥f.ker] [IsCyclic ↥f.range], IsCyclic M := by sorry

-- @@Group.isCyclic_of_coprime_card_ker|tc-group-to-monoid
example : ∀ {M : Type*} {N : Type*} [inst : CommGroup M] [inst_1 : Monoid N] (f : M →* N),
    (Nat.card ↥f.ker).Coprime (Nat.card N) → ∀ [IsCyclic ↥f.ker] [hN : IsCyclic N], Function.Surjective ⇑f → IsCyclic M := by sorry

-- @@Group.isCyclic_of_coprime_card_range_card_ker|tc-group-to-monoid
example : ∀ {M : Type*} {N : Type*} [inst : CommGroup M] [inst_1 : Monoid N] (f : M →* N),
    (Nat.card ↥f.ker).Coprime (Nat.card ↥f.range) → ∀ [IsCyclic ↥f.ker] [IsCyclic ↥f.range], IsCyclic M := by sorry

-- @@Group.primeFactors_exponent_eq_primeFactors_card|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] [Finite G], (Monoid.exponent G).primeFactors = (Nat.card G).primeFactors := by sorry
