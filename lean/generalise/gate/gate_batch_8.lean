import Mathlib

-- @@IsPGroup.bot_lt_center|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type*} [inst : DivisionMonoid G],
    IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] [Finite G], ⊥ < Subgroup.center G := by sorry

-- @@Group.primeFactors_exponent_eq_primeFactors_card|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] [Finite G], (Monoid.exponent G).primeFactors = (Nat.card G).primeFactors := by sorry

-- @@IsPGroup.bot_lt_center|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type*} [inst : Monoid G],
    IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] [Finite G], ⊥ < Subgroup.center G := by sorry

-- @@IsAddCyclic.card_nsmulAddMonoidHom_ker|tc-finite-drop
example : ∀ (G : Type*) [inst : AddCommGroup G] [IsAddCyclic G] (d : ℕ),
    Nat.card ↥(nsmulAddMonoidHom d).ker = (Nat.card G).gcd d := by sorry

-- @@IsAddCyclic.card_nsmulAddMonoidHom_range|tc-finite-drop
example : ∀ (G : Type*) [inst : AddCommGroup G] [hG : IsAddCyclic G] (d : ℕ),
    Nat.card ↥(nsmulAddMonoidHom d).range = Nat.card G / (Nat.card G).gcd d := by sorry

-- @@IsAddCyclic.ext|tc-finite-drop
example : ∀ {G : Type*} [inst : AddGroup G] [IsAddCyclic G] {d : ℕ} {a b : ZMod d},
    Nat.card G = d → (∀ (t : G), a.val • t = b.val • t) → a = b := by sorry

-- @@IsCyclic.ext|tc-finite-drop
example : ∀ {G : Type*} [inst : Group G] [IsCyclic G] {d : ℕ} {a b : ZMod d},
    Nat.card G = d → (∀ (t : G), t ^ a.val = t ^ b.val) → a = b := by sorry

-- @@IsAddKleinFour.card_four'|tc-fintype-drop
example : ∀ {G : Type*} [inst : AddGroup G] [IsAddKleinFour G], Fintype.card G = 4 := by sorry

-- @@IsAddKleinFour.eq_finset_univ|tc-fintype-drop
example : ∀ {G : Type*} [inst : AddGroup G] [IsAddKleinFour G] [inst_3 : DecidableEq G] {x y : G},
    x ≠ 0 → y ≠ 0 → x ≠ y → {x + y, x, y, 0} = Finset.univ := by sorry

-- @@IsCyclic.ext|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [Finite G] [IsCyclic G] {d : ℕ} {a b : ZMod d},
    Nat.card G = d → (∀ (t : G), t ^ a.val = t ^ b.val) → a = b := by sorry

-- @@MulDistribMulAction.toMonoidHomZModOfIsCyclic._proof_1|tc-group-to-divisionmonoid
example : ∀ (G : Type*) [inst : DivisionMonoid G] (M : Type*) [inst_1 : Monoid M] [inst_2 : IsCyclic G]
    [inst_3 : MulDistribMulAction M G] {n : ℕ}, Nat.card G = n → ↑⋯.choose = 1 := by sorry

-- @@IsCyclic.ext|tc-group-to-monoid
example : ∀ {G : Type*} [inst : Monoid G] [Finite G] [IsCyclic G] {d : ℕ} {a b : ZMod d},
    Nat.card G = d → (∀ (t : G), t ^ a.val = t ^ b.val) → a = b := by sorry

-- @@MulDistribMulAction.toMonoidHomZModOfIsCyclic._proof_1|tc-group-to-monoid
example : ∀ (G : Type*) [inst : Monoid G] (M : Type*) [inst_1 : Monoid M] [inst_2 : IsCyclic G]
    [inst_3 : MulDistribMulAction M G] {n : ℕ}, Nat.card G = n → ↑⋯.choose = 1 := by sorry

-- @@IsKleinFour.card_four'|tc-group-to-divisionmonoid
example : ∀ {G : Type*} [inst : DivisionMonoid G] [inst_1 : Fintype G] [IsKleinFour G], Fintype.card G = 4 := by sorry

-- @@IsKleinFour.casesOn|tc-group-to-divisionmonoid
example : {G : Type*} →
    [inst : DivisionMonoid G] →
      {motive : IsKleinFour G → Sort u} →
        (t : IsKleinFour G) →
          ((card_four : Nat.card G = 4) → (exponent_two : Monoid.exponent G = 2) → motive ⋯) → motive t := by sorry
