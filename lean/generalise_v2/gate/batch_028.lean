import Mathlib

-- CANDIDATE v2-0420|eq_mul_inv_iff_mul_eq|tc-group-to-monoid
example : ∀ {G : Type u_3} [inst : Monoid G] {a b c : G}, a = b * c⁻¹ ↔ a * c = b := by sorry

-- CANDIDATE v2-0421|Polynomial.card_roots_le_map_of_injective|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {B : Type u_2} [inst : CommRing A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors A] [inst_3 : IsDomain B]
  {p : Polynomial A} {f : A →+* B}, Function.Injective ⇑f → p.roots.card ≤ (Polynomial.map f p).roots.card := by sorry

-- CANDIDATE v2-0422|Polynomial.Chebyshev.degree_U_natCast|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] [IsDomain R] [NeZero 2] (n : ℕ), (Polynomial.Chebyshev.U R ↑n).degree = ↑n := by sorry

-- CANDIDATE v2-0423|Polynomial.degree_mod_lt|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] (p : Polynomial R) {q : Polynomial R}, q ≠ 0 → (p % q).degree < q.degree := by sorry

-- CANDIDATE v2-0424|Polynomial.degree_mod_lt|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] (p : Polynomial R) {q : Polynomial R}, q ≠ 0 → (p % q).degree < q.degree := by sorry

-- CANDIDATE v2-0425|isCyclic_of_surjective|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] {F : Type u_4} [hH : IsCyclic G']
  [inst_2 : FunLike F G' G] [MonoidHomClass F G' G] (f : F), Function.Surjective ⇑f → IsCyclic G := by sorry

-- CANDIDATE v2-0426|isCyclic_of_surjective|tc-group-to-monoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : Monoid G] [inst_1 : Group G'] {F : Type u_4} [hH : IsCyclic G']
  [inst_2 : FunLike F G' G] [MonoidHomClass F G' G] (f : F), Function.Surjective ⇑f → IsCyclic G := by sorry

-- CANDIDATE v2-0427|Polynomial.card_roots_le_one_of_irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R}, Irreducible p → p.roots.card ≤ 1 := by sorry

-- CANDIDATE v2-0428|Polynomial.Chebyshev.degree_U_neg_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R], (Polynomial.Chebyshev.U R (-1)).degree = ⊥ := by sorry

-- CANDIDATE v2-0429|Polynomial.degree_normalize|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R} [inst_1 : DecidableEq R], (normalize p).degree = p.degree := by sorry

-- CANDIDATE v2-0430|Polynomial.degree_normalize|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p : Polynomial R} [inst_1 : DecidableEq R], (normalize p).degree = p.degree := by sorry

-- CANDIDATE v2-0431|isSimpleGroup_of_prime_card|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DivisionMonoid α] {p : ℕ} [hp : Fact (Nat.Prime p)], Nat.card α = p → IsSimpleGroup α := by sorry

-- CANDIDATE v2-0432|isSimpleGroup_of_prime_card|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Monoid α] {p : ℕ} [hp : Fact (Nat.Prime p)], Nat.card α = p → IsSimpleGroup α := by sorry

-- CANDIDATE v2-0433|Polynomial.card_roots_map_le_degree|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : CommRing B] [inst_2 : NoZeroDivisors B] {f : A →+* B}
  (p : Polynomial A), p ≠ 0 → ↑(Polynomial.map f p).roots.card ≤ p.degree := by sorry

-- CANDIDATE v2-0434|Polynomial.Chebyshev.degree_U_of_ne_neg_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] [IsDomain R] [NeZero 2] (n : ℤ),
  n ≠ -1 → (Polynomial.Chebyshev.U R n).degree = ↑((n + 1).natAbs - 1) := by sorry
