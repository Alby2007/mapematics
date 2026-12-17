import Mathlib

-- CANDIDATE v2-0030|CommGroup.equiv_free_prod_prod_multiplicative_zmod|tc-group-to-divisionmonoid
example : ∀ (G : Type u_1) [inst : CommDivisionMonoid G] [hG : Group.FG G],
  ∃ ι j x x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)),
      ∃ e, Nonempty (G ≃* (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by sorry

-- CANDIDATE v2-0031|CommGroup.equiv_free_prod_prod_multiplicative_zmod|tc-group-to-monoid
example : ∀ (G : Type u_1) [inst : CommMonoid G] [hG : Group.FG G],
  ∃ ι j x x p,
    ∃ (_ : ∀ (i : ι), Nat.Prime (p i)),
      ∃ e, Nonempty (G ≃* (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by sorry

-- CANDIDATE v2-0032|Ideal.span_singleton_eq_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {α : Type u} [inst : CommSemiring α] [NoZeroDivisors α] {x y : α}, Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by sorry

-- CANDIDATE v2-0033|Polynomial.IsDistinguishedAt.coe_natDegree_eq_order_map|rw-ideal-twosided
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R} [I.IsTwoSided] (f h : PowerSeries R) {g : Polynomial R},
  g.IsDistinguishedAt I →
    PowerSeries.constantCoeff h ∉ I → f = ↑g * h → ↑g.natDegree = ((PowerSeries.map (Ideal.Quotient.mk I)) f).order := by sorry

-- CANDIDATE v2-0034|Polynomial.card_roots_X_pow_sub_C|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {n : ℕ},
 0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by sorry

-- CANDIDATE v2-0035|Fintype.not_linearIndependent_iff|tc-commgroup-to-group
example : ∀ {ι : Type u'} {R : Type u_2} {M : Type u_4} [inst : Ring R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M]
  {v : ι → M} [inst_3 : Fintype ι], ¬LinearIndependent R v ↔ ∃ g, ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by sorry

-- CANDIDATE v2-0036|Polynomial.IsPrimitive.mul|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] [NormalizedGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → q.IsPrimitive → (p * q).IsPrimitive := by sorry

-- CANDIDATE v2-0037|num_dvd_of_is_root|tc-field-to-commring-domain
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : CommRing K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by sorry

-- CANDIDATE v2-0038|num_dvd_of_is_root|tc-field-to-divisionring
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : DivisionRing K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by sorry

-- CANDIDATE v2-0039|IsPGroup.center_nontrivial|tc-finite-drop
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by sorry

-- CANDIDATE v2-0040|MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group|tc-finite-drop-guarded
example : ∀ (G : Type u) (X : Type v) [inst : Group G] [inst_1 : MulAction G X] [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))], ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by sorry

-- CANDIDATE v2-0041|DihedralGroup.card|tc-group-to-divisionmonoid
example : ∀ {n : ℕ} [inst : NeZero n], Fintype.card (DihedralDivisionMonoid n) = 2 * n := by sorry

-- CANDIDATE v2-0042|DihedralGroup.card|tc-group-to-monoid
example : ∀ {n : ℕ} [inst : NeZero n], Fintype.card (DihedralMonoid n) = 2 * n := by sorry

-- CANDIDATE v2-0043|Polynomial.IsEisensteinAt.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by sorry

-- CANDIDATE v2-0044|Polynomial.IsDistinguishedAt.degree_eq_coe_lift_order_map|rw-ideal-twosided
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R} [I.IsTwoSided] (f h : PowerSeries R) {g : Polynomial R}
  (distinguish : g.IsDistinguishedAt I) (notMem : PowerSeries.constantCoeff h ∉ I) (eq : f = ↑g * h),
  g.degree = ↑(((PowerSeries.map (Ideal.Quotient.mk I)) f).order.lift ⋯) := by sorry
