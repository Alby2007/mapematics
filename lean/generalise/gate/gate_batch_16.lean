import Mathlib

-- @@Multiset.prod_X_sub_C_dvd_iff_le_roots|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [inst_1 : NoZeroDivisors R] {p : Polynomial R},
    p ≠ 0 → ∀ (s : Multiset R), (Multiset.map (fun a => Polynomial.X - Polynomial.C a) s).prod ∣ p ↔ s ≤ p.roots := by sorry

-- @@EuclideanDomain.casesOn|tc-commring-to-ring
example : {R : Type*} →
    {motive : EuclideanDomain R → Sort u_1} →
      (t : EuclideanDomain R) →
        ([toCommRing : Ring R] →
            [toNontrivial : Nontrivial R] →
              (quotient : R → R → R) →
                (quotient_zero : ∀ (a : R), quotient a 0 = 0) →
                  (remainder : R → R → R) →
                    (quotient_mul_add_remainder_eq : ∀ (a b : R), b * quotient a b + remainder a b = a) →
                      (r : R → R → Prop) →
                        [r_wellFounded : WellFounded r] →
                          (remainder_lt : ∀ (a : R) {b : R}, b ≠ 0 → r (remainder a b) b) →
                            (mul_left_not_lt : ∀ (a : R) {b : R}, b ≠ 0 → ¬r (a * b) a) →
                              motive
                                { toCommRing := toCommRing, toNontrivial := toNontrivial, quotient := quotient,
                                  quotient_zero := quotient_zero, remainder := remainder,
                                  quotient_mul_add_remainder_eq := quotient_mul_add_remainder_eq, r := r,
                                  r_wellFounded := r_wellFounded, remainder_lt := remainder_lt,
                                  mul_left_not_lt := mul_left_not_lt }) →
          motive t := by sorry

-- @@EuclideanDomain.mk|tc-commring-to-ring
example : {R : Type*} →
    [toCommRing : Ring R] →
      [toNontrivial : Nontrivial R] →
        (quotient : R → R → R) →
          (∀ (a : R), quotient a 0 = 0) →
            (remainder : R → R → R) →
              (∀ (a b : R), b * quotient a b + remainder a b = a) →
                (r : R → R → Prop) →
                  [r_wellFounded : WellFounded r] →
                    (∀ (a : R) {b : R}, b ≠ 0 → r (remainder a b) b) →
                      (∀ (a : R) {b : R}, b ≠ 0 → ¬r (a * b) a) → EuclideanDomain R := by sorry

-- @@Finset.gcd_eq_sum_mul|tc-commring-to-ring
example : ∀ {R : Type*} {α : Type*} [inst : Ring R] [IsBezout R] [inst_2 : NormalizedGCDMonoid R] (s : Finset α)
    (f : α → R), ∃ g, s.gcd f = ∑ a ∈ s, f a * g a := by sorry

-- @@Irreducible.coprime_iff_not_dvd|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [IsBezout R] {p n : R}, Irreducible p → (IsCoprime p n ↔ ¬p ∣ n) := by sorry

-- @@Ideal.Quotient.eq_zero_iff_dvd|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (x y : R), (Ideal.Quotient.mk (Ideal.span {x})) y = 0 ↔ x ∣ y := by sorry

-- @@Ideal.Quotient.field._proof_10|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (I : Ideal R) [inst_1 : I.IsMaximal],
    autoParam (∀ (q : ℚ), ↑q = ↑q.num / ↑q.den) DivisionRing.ratCast_def._autoParam := by sorry

-- @@Ideal.finsuppTotal._proof_1|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R], RingHomCompTriple (RingHom.id R) (RingHom.id R) (RingHom.id R) := by sorry

-- @@Ideal.finsuppTotal_apply_eq_of_fintype|tc-commring-to-ring
example : ∀ {ι : Type*} {M : Type*} [inst : AddCommGroup M] {R : Type*} [inst_1 : Ring R]
    [inst_2 : _root_.Module R M] (I : Ideal R) {v : ι → M} [inst_3 : Fintype ι] (f : ι →₀ ↥I),
    (Ideal.finsuppTotal ι M I v) f = ∑ i, ↑(f i) • v i := by sorry

-- @@Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R],
    ¬IsField R → ∀ {p : R}, Irreducible p ↔ Ideal.IsMaximal (R ∙ p) := by sorry

-- @@IsBezout.span_gcd_eq_span_gcd|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [inst_1 : IsBezout R] [NoZeroDivisors R] [inst_3 : GCDMonoid R] (x y : R),
    Ideal.span {gcd x y} = Ideal.span {IsBezout.gcd x y} := by sorry

-- @@Ideal.multiset_prod_eq_bot._simp_1|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommSemiring R] [NoZeroDivisors R] {s : Multiset (Ideal R)}, (s.prod = ⊥) = (⊥ ∈ s) := by sorry

-- @@Ideal.multiset_prod_eq_bot|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommSemiring R] [NoZeroDivisors R] {s : Multiset (Ideal R)}, s.prod = ⊥ ↔ ⊥ ∈ s := by sorry

-- @@Irreducible.isRoot_eq_bot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {p : Polynomial R} [IsDomain R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by sorry

-- @@Irreducible.not_isRoot_of_natDegree_ne_one|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {p : Polynomial R} [IsDomain R],
    Irreducible p → p.natDegree ≠ 1 → ∀ {x : R}, ¬p.IsRoot x := by sorry
