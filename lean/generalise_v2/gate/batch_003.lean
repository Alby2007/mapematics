import Mathlib

-- CANDIDATE v2-0045|Polynomial.card_roots_le_map|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Polynomial.map f p ≠ 0 → (Set.ncard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by sorry

-- CANDIDATE v2-0046|Polynomial.disjoint_ker_aeval_of_isCoprime|tc-commgroup-to-group
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  {p q : Polynomial R}, IsCoprime p q → Disjoint ((Polynomial.aeval f) p).ker ((Polynomial.aeval f) q).ker := by sorry

-- CANDIDATE v2-0047|Polynomial.X_sub_C_dvd_sub_C_eval|tc-commring-to-ring
example : ∀ {R : Type u} {a : R} [inst : Ring R] {p : Polynomial R},
  Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (Polynomial.eval a p) := by sorry

-- CANDIDATE v2-0048|Field.exists_primitive_element|tc-field-to-commring-domain
example : ∀ (F : Type u_1) (E : Type u_2) [inst : CommRing F] [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E], ∃ α, F⟮α⟯ = ⊤ := by sorry

-- CANDIDATE v2-0049|Field.exists_primitive_element|tc-field-to-divisionring
example : ∀ (F : Type u_1) (E : Type u_2) [inst : DivisionRing F] [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E], ∃ α, F⟮α⟯ = ⊤ := by sorry

-- CANDIDATE v2-0050|alternatingGroup_eq_sign_ker|tc-finite-drop
example : ∀ {α : Type u_1} [inst_1 : DecidableEq α], alternatingGroup α = Equiv.Perm.sign.ker := by sorry

-- CANDIDATE v2-0051|Sylow.card_dvd_index|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] (P : Sylow p G), Nat.card (Sylow p G) ∣ (↑P).index := by sorry

-- CANDIDATE v2-0052|DihedralGroup.nat_card|tc-group-to-divisionmonoid
example : ∀ {n : ℕ}, Nat.card (DihedralDivisionMonoid n) = 2 * n := by sorry

-- CANDIDATE v2-0053|DihedralGroup.nat_card|tc-group-to-monoid
example : ∀ {n : ℕ}, Nat.card (DihedralMonoid n) = 2 * n := by sorry

-- CANDIDATE v2-0054|Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p : Polynomial R},
  p.IsPrimitive → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- CANDIDATE v2-0055|Ideal.Quotient.alg_map_eq|rw-ideal-twosided
example : ∀ (R₁ : Type u_1) [inst : CommSemiring R₁] {A : Type u_5} [inst_1 : Ring A] [inst_2 : Algebra R₁ A] (I : Ideal A) [I.IsTwoSided],
  algebraMap R₁ (A ⧸ I) = (algebraMap A (A ⧸ I)).comp (algebraMap R₁ A) := by sorry

-- CANDIDATE v2-0056|Polynomial.card_roots_le_map_of_injective|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Function.Injective ⇑f → (Set.ncard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by sorry

-- CANDIDATE v2-0057|Polynomial.linearIndependent_powers_iff_aeval|tc-commgroup-to-group
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddGroup M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  (v : M), (LinearIndependent R fun n => (f ^ n) v) ↔ ∀ (p : Polynomial R), ((Polynomial.aeval f) p) v = 0 → p = 0 := by sorry

-- CANDIDATE v2-0058|Polynomial.card_roots|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] [inst_1 : IsDomain R] {p : Polynomial R}, p ≠ 0 → ↑p.roots.card ≤ p.degree := by sorry

-- CANDIDATE v2-0059|Field.exists_primitive_element_of_finite_bot|tc-field-to-commring-domain
example : ∀ (F : Type u_1) [inst : CommRing F] (E : Type u_2) [inst_1 : Field E] [inst_2 : Algebra F E] [Finite F]
  [FiniteDimensional F E], ∃ α, F⟮α⟯ = ⊤ := by sorry
