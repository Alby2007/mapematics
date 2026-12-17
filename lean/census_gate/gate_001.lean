import Mathlib

-- @@v2-0026|den_dvd_of_is_root|tc-field-to-commring-domain
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : CommRing K] [IsDomain K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by sorry

-- @@v2-0032|Ideal.span_singleton_eq_span_singleton|tc-isdomain-to-nozerodivisors
example : ∀ {α : Type u} [inst : CommSemiring α] [NoZeroDivisors α] {x y : α}, Ideal.span {x} = Ideal.span {y} ↔ Associated x y := by sorry

-- @@v2-0033|Polynomial.IsDistinguishedAt.coe_natDegree_eq_order_map|rw-ideal-twosided
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R} [I.IsTwoSided] (f h : PowerSeries R) {g : Polynomial R},
  g.IsDistinguishedAt I →
    PowerSeries.constantCoeff h ∉ I → f = ↑g * h → ↑g.natDegree = ((PowerSeries.map (Ideal.Quotient.mk I)) f).order := by sorry

-- @@v2-0034|Polynomial.card_roots_X_pow_sub_C|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {n : ℕ},
 0 < n → ∀ (a : R), (Polynomial.X ^ n - Polynomial.C a).roots.card ≤ n := by sorry

-- @@v2-0037|num_dvd_of_is_root|tc-field-to-commring-domain
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : CommRing K] [IsDomain K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by sorry

-- @@v2-0039|IsPGroup.center_nontrivial|tc-finite-drop
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G], IsPGroup p G → ∀ [hp : Fact (Nat.Prime p)] [Nontrivial G] , Nontrivial ↥(Subgroup.center G) := by sorry

-- @@v2-0043|Polynomial.IsEisensteinAt.irreducible|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u} [inst : CommRing R] [NoZeroDivisors R] {𝓟 : Ideal R} {f : Polynomial R},
  f.IsEisensteinAt 𝓟 → 𝓟.IsPrime → f.IsPrimitive → 0 < f.natDegree → Irreducible f := by sorry

-- @@v2-0044|Polynomial.IsDistinguishedAt.degree_eq_coe_lift_order_map|rw-ideal-twosided
example : ∀ {R : Type u_1} [inst : Ring R] {I : Ideal R} [I.IsTwoSided] (f h : PowerSeries R) {g : Polynomial R}
  (distinguish : g.IsDistinguishedAt I) (notMem : PowerSeries.constantCoeff h ∉ I) (eq : f = ↑g * h),
  g.degree = ↑(((PowerSeries.map (Ideal.Quotient.mk I)) f).order.lift ⋯) := by sorry

-- @@v2-0045|Polynomial.card_roots_le_map|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → (Set.encard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by sorry

-- @@v2-0047|Polynomial.X_sub_C_dvd_sub_C_eval|tc-commring-to-ring
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by sorry

-- @@v2-0054|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- @@v2-0055|Ideal.Quotient.alg_map_eq|rw-ideal-twosided
example : ∀ (R₁ : Type u_1) [inst : CommSemiring R₁] {A : Type u_5} [inst_1 : Ring A] [inst_2 : Algebra R₁ A] (I : Ideal A) [I.IsTwoSided],
  algebraMap R₁ (A ⧸ I) = (algebraMap A (A ⧸ I)).comp (algebraMap R₁ A) := by sorry

-- @@v2-0056|Polynomial.card_roots_le_map_of_injective|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Function.Injective ⇑f → (Set.encard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by sorry

-- @@v2-0059|Field.exists_primitive_element_of_finite_bot|tc-field-to-commring-domain
example : ∀ (F : Type u_1) [inst : CommRing F] [IsDomain F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F]
  [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by sorry

-- @@v2-0061|orderOf_pow|tc-finite-drop
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] {n : ℕ} (x : G), orderOf (x ^ n) = orderOf x / (orderOf x).gcd n := by sorry
