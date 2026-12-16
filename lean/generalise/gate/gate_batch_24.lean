import Mathlib

-- @@Field.exists_primitive_element_of_finite_top|tc-finite-drop
example : ∀ (F : Type*) [inst : Field F] (E : Type*) [inst_1 : Field E] [inst_2 : Algebra F E], ∃ α, F⟮α⟯ = ⊤ := by sorry

-- @@FiniteDimensional.LinearEquiv.quotEquivOfEquiv._proof_1|tc-divisionring-to-ring
example : ∀ {K : Type*} {V : Type*} [inst : Ring K] [inst_1 : AddCommGroup V] [inst_2 : _root_.Module K V]
    {V₂ : Type*} [inst_3 : AddCommGroup V₂] [inst_4 : _root_.Module K V₂] [FiniteDimensional K V]
    [FiniteDimensional K V₂] {p : Subspace K V} {q : Subspace K V₂} (f₁ : ↥p ≃ₗ[K] ↥q) (f₂ : V ≃ₗ[K] V₂),
    Module.finrank K (V ⧸ p) = Module.finrank K (V₂ ⧸ q) := by sorry

-- @@FiniteDimensional.LinearEquiv.quotEquivOfEquiv._proof_2|tc-divisionring-to-ring
example : ∀ {K : Type*} [inst : Ring K], RingHomInvPair (RingHom.id K) (RingHom.id K) := by sorry

-- @@FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq|tc-modulefinite-drop
example : ∀ {R : Type*} {M : Type v} {M' : Type v'} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
    [Module.Free R M] [inst_4 : AddCommMonoid M'] [inst_5 : _root_.Module R M'] [Module.Free R M'] [StrongRankCondition R] [Module.Finite R M'], Nonempty (M ≃ₗ[R] M') ↔ Module.finrank R M = Module.finrank R M' := by sorry

-- @@FiniteDimensional.nonempty_linearEquiv_of_finrank_eq|tc-modulefinite-drop
example : ∀ {R : Type*} {M : Type v} {M' : Type v'} [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M]
    [Module.Free R M] [inst_4 : AddCommMonoid M'] [inst_5 : _root_.Module R M'] [Module.Free R M'] [StrongRankCondition R] [Module.Finite R M'], Module.finrank R M = Module.finrank R M' → Nonempty (M ≃ₗ[R] M') := by sorry

-- @@FiniteField.Polynomial.expand_card|tc-fintype-drop
example : ∀ {K : Type*} [inst : Field K] (f : Polynomial K),
    (Polynomial.expand K (Fintype.card K)) f = f ^ Fintype.card K := by sorry

-- @@FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow|tc-fintype-drop
example : ∀ (K : Type*) [inst : Field K] (L : Type*) [inst_2 : Field L] [inst_3 : Algebra K L]
    [inst_4 : Finite L], Function.Bijective fun n => FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ ↑n := by sorry

-- @@FiniteField.algEquivOfCardEq._proof_1|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] (p : ℕ) [h_prime : Fact (Nat.Prime p)] [Algebra (ZMod p) K], CharP K p := by sorry

-- @@FiniteField.algEquivOfCardEq._proof_3|tc-field-to-divisionring
example : ∀ {K : Type*} {K' : Type*} [inst : DivisionRing K] [inst_1 : Fintype K] [inst_2 : Fintype K'] (p : ℕ)
    [h_prime : Fact (Nat.Prime p)] [inst_3 : Algebra (ZMod p) K],
    Fintype.card K = Fintype.card K' →
      ∀ (n : ℕ+),
        Nat.Prime p ∧ Fintype.card K = p ^ ↑n →
          ∀ (n' : ℕ+),
            Nat.Prime p ∧ Fintype.card K' = p ^ ↑n' → (K ≃ₐ[ZMod p] GaloisField p ↑n) = (K ≃ₐ[ZMod p] GaloisField p ↑n') := by sorry

-- @@FiniteField.algEquivOfCardEq._proof_2|tc-fintype-drop
example : ∀ {K : Type*} (p : ℕ) (n : ℕ+), Nat.Prime p ∧ Fintype.card K = p ^ ↑n → Fintype.card K = p ^ ↑n := by sorry

-- @@FiniteField.algEquivOfCardEq._proof_3|tc-fintype-drop
example : ∀ {K : Type*} {K' : Type*} [inst : Field K] [inst_2 : Fintype K'] (p : ℕ)
    [h_prime : Fact (Nat.Prime p)] [inst_3 : Algebra (ZMod p) K],
    Fintype.card K = Fintype.card K' →
      ∀ (n : ℕ+),
        Nat.Prime p ∧ Fintype.card K = p ^ ↑n →
          ∀ (n' : ℕ+),
            Nat.Prime p ∧ Fintype.card K' = p ^ ↑n' → (K ≃ₐ[ZMod p] GaloisField p ↑n) = (K ≃ₐ[ZMod p] GaloisField p ↑n') := by sorry

-- @@FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow|tc-finite-drop
example : ∀ (K : Type*) [inst : Field K] [inst_1 : Fintype K] (L : Type*) [inst_2 : Field L] [inst_3 : Algebra K L], Function.Bijective fun n => FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ ↑n := by sorry

-- @@FiniteField.bijective_frobeniusAlgHom_pow|tc-finite-drop
example : ∀ (K : Type*) [inst : Field K] [inst_1 : Fintype K] (L : Type*) [inst_2 : Field L] [inst_3 : Algebra K L], Function.Bijective fun n => FiniteField.frobeniusAlgHom K L ^ ↑n := by sorry

-- @@FiniteField.card_algHom_of_finrank_dvd|tc-finite-drop
example : ∀ {F : Type*} {K : Type*} {L : Type*} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K]
    [inst_3 : Field L] [inst_4 : Algebra F L] [inst_6 : Finite K],
    Module.finrank F K ∣ Module.finrank F L → Fintype.card (K →ₐ[F] L) = Module.finrank F K := by sorry

-- @@FiniteField.natCard_algHom_of_finrank_dvd|tc-finite-drop
example : ∀ {F : Type*} {K : Type*} {L : Type*} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K]
    [inst_3 : Field L] [inst_4 : Algebra F L],
    Module.finrank F K ∣ Module.finrank F L → Nat.card (K →ₐ[F] L) = Module.finrank F K := by sorry
