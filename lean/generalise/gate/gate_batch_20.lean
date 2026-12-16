import Mathlib

-- @@Polynomial.isPrimitive_iff_ne_zero|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] (p : Polynomial F), p.IsPrimitive ↔ p ≠ 0 := by sorry

-- @@Polynomial.mem_roots_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} {k : Type y} [inst : Field R] {p : Polynomial R} [inst_1 : CommRing k] [inst_2 : NoZeroDivisors k]
    {f : R →+* k} {x : k}, p ≠ 0 → (x ∈ (Polynomial.map f p).roots ↔ Polynomial.eval₂ f x p = 0) := by sorry

-- @@Polynomial.rootSet_C_mul_X_pow|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} {S : Type v} [inst : Field R] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra R S] {n : ℕ},
    n ≠ 0 → ∀ {a : R}, a ≠ 0 → (Polynomial.C a * Polynomial.X ^ n).rootSet S = {0} := by sorry

-- @@Polynomial.ofMultiset._proof_1|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R], (Multiset.map (fun a => Polynomial.X - Polynomial.C a) 0).prod = 1 := by sorry

-- @@Polynomial.ofMultiset._proof_2|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (a b : Multiset R),
    (Multiset.map (fun a => Polynomial.X - Polynomial.C a) (a + b)).prod =
      (Multiset.map (fun a => Polynomial.X - Polynomial.C a) a).prod *
        (Multiset.map (fun a => Polynomial.X - Polynomial.C a) b).prod := by sorry

-- @@Polynomial.qsmul_eq_C_mul|tc-divisionring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (a : ℚ) (f : Polynomial R), a • f = Polynomial.C ↑a * f := by sorry

-- @@Polynomial.smul_mem_rootSet_iff|tc-group-to-divisionmonoid
example : ∀ {R : Type*} {S : Type v} [inst : CommRing R] [inst_1 : IsDomain R] [inst_2 : CommRing S] [inst_3 : Algebra S R]
    {G : Type*} [inst_4 : DivisionMonoid G] [inst_5 : MulSemiringAction G R] [SMulCommClass G S R] {f : Polynomial S} {g : G}
    {x : R}, g • x ∈ f.rootSet R ↔ x ∈ f.rootSet R := by sorry

-- @@Polynomial.smul_mem_rootSet_iff|tc-group-to-monoid
example : ∀ {R : Type*} {S : Type v} [inst : CommRing R] [inst_1 : IsDomain R] [inst_2 : CommRing S] [inst_3 : Algebra S R]
    {G : Type*} [inst_4 : Monoid G] [inst_5 : MulSemiringAction G R] [SMulCommClass G S R] {f : Polynomial S} {g : G}
    {x : R}, g • x ∈ f.rootSet R ↔ x ∈ f.rootSet R := by sorry

-- @@RingEquiv.euclideanDomain._proof_1|tc-commring-to-ring
example : ∀ {R : Type*} {S : Type*} [inst : EuclideanDomain R] [inst_1 : Ring S] (e : S ≃+* R) (a : S),
    e.symm (e a / e 0) = 0 := by sorry

-- @@RingEquiv.euclideanDomain._proof_2|tc-commring-to-ring
example : ∀ {R : Type*} {S : Type*} [inst : EuclideanDomain R] [inst_1 : Ring S] (e : S ≃+* R) (a b : S),
    b * e.symm (e a / e b) + e.symm (e a % e b) = a := by sorry

-- @@RingHom.fintypeRange|tc-fintype-drop
example : {R : Type*} →
    {S : Type v} →
      [inst : NonAssocRing R] →
        [inst_1 : NonAssocRing S] → → [DecidableEq S] → (f : R →+* S) → Fintype ↥f.range := by sorry

-- @@Subring.card_top|tc-fintype-drop
example : ∀ (R : Type*) [inst : NonAssocRing R], Fintype.card ↥⊤ = Fintype.card R := by sorry

-- @@RingHom.fintypeRangeS|tc-fintype-drop
example : {R : Type*} →
    {S : Type v} →
      [inst : NonAssocSemiring R] →
        [inst_1 : NonAssocSemiring S] → → [DecidableEq S] → (f : R →+* S) → Fintype ↥f.rangeS := by sorry

-- @@Subsemiring.decidableMemCenter|tc-fintype-drop
example : {R : Type*} → [inst : Semiring R] → [DecidableEq R] → → DecidablePred fun x => x ∈ Subsemiring.center R := by sorry

-- @@Subring.center.coe_div|tc-divisionring-to-ring
example : ∀ {K : Type*} [inst : Ring K] (a b : ↥(Subring.center K)), ↑(a / b) = ↑a / ↑b := by sorry
