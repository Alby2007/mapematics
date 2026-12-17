import Mathlib

-- CANDIDATE v2-0456|Polynomial.linearIndependent_powers_iff_aeval|tc-group-to-monoid
example : ∀ {R : Type u} {M : Type w} [inst : CommRing R] [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M)
  (v : M), (LinearIndependent R fun n => (f ^ n) v) ↔ ∀ (p : Polynomial R), ((Polynomial.aeval f) p) v = 0 → p = 0 := by
  exact?

-- CANDIDATE v2-0080|Polynomial.irreducible_of_eisenstein_criterion|tc-commring-to-ring
example : ∀ {R : Type u_1} [inst : Ring R] [IsDomain R] {f : Polynomial R} {P : Ideal R},
  P.IsPrime →
    f.leadingCoeff ∉ P →
      (∀ (n : ℕ), ↑n < f.degree → f.coeff n ∈ P) → 0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  exact?

-- CANDIDATE v2-0160|MulAction.toPerm_injective|tc-group-to-divisionmonoid
example : ∀ {α : Type u_5} {β : Type u_6} [inst : DivisionMonoid α] [inst_1 : MulAction α β] [FaithfulSMul α β],
  Function.Injective MulAction.toPerm := by
  exact?

-- CANDIDATE v2-0103|FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic|tc-field-to-commring-domain
example : ∀ (K : Type u_1) [inst : CommRing K] [inst_1 : Fintype K] (L : Type u_3) [inst_2 : Field L] [inst_3 : Algebra K L]
  [inst_4 : Finite L], orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L := by
  exact?

-- CANDIDATE v2-0373|Polynomial.aroots_smul_nonzero|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T), a ≠ 0 → (a • p).aroots S = p.aroots S := by
  exact?

-- CANDIDATE v2-0110|Ideal.Quotient.isUnit_mk_pow_of_notMem|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] [I.IsMaximal] {n : ℕ} {x : S},
  x ∉ I → IsUnit ((Ideal.Quotient.mk (I ^ n)) x) := by
  exact?

-- CANDIDATE v2-0089|Polynomial.card_roots_map_le_natDegree|rw-roots-to-evalset
example : ∀ {A : Type u_3} {B : Type u_4} [inst : Semiring A] [inst_1 : Ring B] {f : A →+* B}
 (p : Polynomial A), (Polynomial.map f p).roots.card ≤ p.natDegree := by
  exact?

-- CANDIDATE v2-0256|Submodule.index_smul_le|tc-finite-drop
example : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddCommGroup M] [inst_2 : _root_.Module R M] (I : Ideal R) {N : Submodule R M} (s : Finset M), Submodule.span R ↑s = N → (I • N).toAddSubgroup.index ≤ (Submodule.toAddSubgroup I).index ^ s.card * N.toAddSubgroup.index := by
  exact?

-- CANDIDATE v2-0018|IsPGroup.iff_card|tc-finite-drop-guarded
example : ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [Fact (Nat.Prime p)] , IsPGroup p G ↔ ∃ n, Nat.card G = p ^ n := by
  exact?

-- CANDIDATE v2-0168|isOfFinOrder_of_finite|tc-finite-drop
example : ∀ {G : Type u_1} [inst : LeftCancelMonoid G] (x : G), IsOfFinOrder x := by
  exact?
