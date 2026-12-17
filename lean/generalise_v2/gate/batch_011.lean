import Mathlib

-- CANDIDATE v2-0165|Ideal.eval₂_C_mk_eq_zero|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R},
  ∀ f ∈ Ideal.map Polynomial.C I, (Polynomial.eval₂RingHom (Polynomial.C.comp (Ideal.Quotient.mk I)) Polynomial.X) f = 0 := by sorry

-- CANDIDATE v2-0166|Irreducible.separable|tc-field-to-commring-domain
example : ∀ {F : Type u} [inst : CommRing F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable := by sorry

-- CANDIDATE v2-0167|Irreducible.separable|tc-field-to-divisionring
example : ∀ {F : Type u} [inst : DivisionRing F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable := by sorry

-- CANDIDATE v2-0168|isOfFinOrder_of_finite|tc-finite-drop
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] (x : G), IsOfFinOrder x := by sorry

-- CANDIDATE v2-0169|FixedPoints.finrank_le_card|tc-finite-drop-guarded
example : ∀ (G : Type u) [inst : Group G] (F : Type v) [inst_1 : Field F] [inst_2 : MulSemiringAction G F] , Module.finrank (↥(FixedPoints.subfield G F)) F ≤ Fintype.card G := by sorry

-- CANDIDATE v2-0170|MulEquiv.isCyclic|tc-group-to-divisionmonoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : DivisionMonoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by sorry

-- CANDIDATE v2-0171|MulEquiv.isCyclic|tc-group-to-monoid
example : ∀ {G : Type u_2} {G' : Type u_3} [inst : Monoid G] [inst_1 : Group G'] (e : G ≃* G'), IsCyclic G ↔ IsCyclic G' := by sorry

-- CANDIDATE v2-0172|Polynomial.Chebyshev.degree_T|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero 2] (n : ℤ), (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by sorry

-- CANDIDATE v2-0173|Ideal.is_fg_degreeLE|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ), (I.degreeLE ↑n).FG := by sorry

-- CANDIDATE v2-0174|IsAlgClosed.exists_root|tc-field-to-commring-domain
example : ∀ {k : Type u} [inst : CommRing k] [IsAlgClosed k] (p : Polynomial k), p.degree ≠ 0 → ∃ x, p.IsRoot x := by sorry

-- CANDIDATE v2-0175|IsAlgClosed.exists_root|tc-field-to-divisionring
example : ∀ {k : Type u} [inst : DivisionRing k] [IsAlgClosed k] (p : Polynomial k), p.degree ≠ 0 → ∃ x, p.IsRoot x := by sorry

-- CANDIDATE v2-0176|MvPolynomial.map_mvPolynomial_eq_eval₂|tc-finite-drop
example : ∀ {R : Type u} {σ : Type v} [inst : CommRing R] {S : Type u_2} [inst_1 : CommSemiring S] (ϕ : MvPolynomial σ R →+* S) (p : MvPolynomial σ R), ϕ p = MvPolynomial.eval₂ (ϕ.comp MvPolynomial.C) (fun s => ϕ (MvPolynomial.X s)) p := by sorry

-- CANDIDATE v2-0177|linearIndependent_le_span|tc-finite-drop-guarded
example : ∀ {R : Type u} {M : Type v} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] [StrongRankCondition R] {ι : Type u_2} (v : ι → M), LinearIndependent R v → ∀ (w : Set M) , Submodule.span R w = ⊤ → Cardinal.mk ι ≤ ↑(Fintype.card ↑w) := by sorry

-- CANDIDATE v2-0178|Subgroup.card_subgroup_dvd_card|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DivisionMonoid α] (s : Subgroup α), Nat.card ↥s ∣ Nat.card α := by sorry

-- CANDIDATE v2-0179|Subgroup.card_subgroup_dvd_card|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Monoid α] (s : Subgroup α), Nat.card ↥s ∣ Nat.card α := by sorry
