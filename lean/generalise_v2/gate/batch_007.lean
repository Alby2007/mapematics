import Mathlib

-- CANDIDATE v2-0105|Fintype.not_linearIndependent_iff|tc-finite-drop
example : ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] {v : ι → M} , ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by sorry

-- CANDIDATE v2-0106|nat_card_alternatingGroup|tc-finite-drop-guarded
example : ∀ {α : Type u_1} [inst_1 : DecidableEq α] [Nontrivial α], Nat.card ↥(alternatingGroup α) = (Nat.card α).factorial / 2 := by sorry

-- CANDIDATE v2-0107|IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by sorry

-- CANDIDATE v2-0108|IsPGroup.isMulCommutative_of_card_eq_prime_sq|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] [Fact (Nat.Prime p)], Nat.card G = p ^ 2 → IsMulCommutative G := by sorry

-- CANDIDATE v2-0109|minpoly.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : Ring B] [inst_2 : Algebra A B] {x : B} [NoZeroDivisors A]
  [IsDomain B], IsIntegral A x → Irreducible (minpoly A x) := by sorry

-- CANDIDATE v2-0110|Ideal.Quotient.isUnit_mk_pow_of_notMem|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ} {x : S},
  x ∉ I → IsUnit ((Ideal.Quotient.mk (I ^ n)) x) := by sorry

-- CANDIDATE v2-0111|Polynomial.card_roots_sub_C'|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} {a : R},
 0 < p.degree → (p - Polynomial.C a).roots.card ≤ p.natDegree := by sorry

-- CANDIDATE v2-0112|Submodule.finite_quotient_smul|tc-commgroup-to-group
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] (I : Ideal R)
  {N : Submodule R M} [Finite (R ⧸ I)] [Finite (M ⧸ N)], N.FG → Finite (M ⧸ I • N) := by sorry

-- CANDIDATE v2-0113|num_dvd_of_is_root|tc-commring-to-ring
example : ∀ {A : Type u_1} {K : Type u_2} [inst : Ring A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by sorry

-- CANDIDATE v2-0114|FixedPoints.finrank_le_card|tc-field-to-commring-domain
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : CommRing F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- CANDIDATE v2-0115|FixedPoints.finrank_le_card|tc-field-to-divisionring
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : DivisionRing F] [inst_2 : MulSemiringAction G F] [inst_3 : Fintype G],
  Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- CANDIDATE v2-0116|Equiv.Perm.IsCycle.orderOf|tc-finite-drop
example : ∀ {α : Type u_2} {f : Equiv.Perm α} [inst : DecidableEq α] , f.IsCycle → orderOf f = f.support.card := by sorry

-- CANDIDATE v2-0117|pow_card_eq_one|tc-finite-drop-guarded
example : ∀ {G : Type u_1} [inst : Group G] {x : G}, x ^ Fintype.card G = 1 := by sorry

-- CANDIDATE v2-0118|IsPGroup.of_card|tc-group-to-divisionmonoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : DivisionMonoid G] {n : ℕ}, Nat.card G = p ^ n → IsPGroup p G := by sorry

-- CANDIDATE v2-0119|IsPGroup.of_card|tc-group-to-monoid
example : ∀ {p : ℕ} {G : Type u_1} [inst : Monoid G] {n : ℕ}, Nat.card G = p ^ n → IsPGroup p G := by sorry
