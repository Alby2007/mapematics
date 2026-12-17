import Mathlib

-- CANDIDATE v2-0466|Polynomial.div_def|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] {p q : Polynomial R},
  p / q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by
  aesop?

-- CANDIDATE v2-0083|FiniteField.nonempty_algHom_iff_finrank_dvd|tc-finite-drop
example : ∀ {F : Type u_3} {K : Type u_4} {L : Type u_5} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K] [inst_3 : Field L] [inst_4 : Algebra F L] , Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by
  aesop?

-- CANDIDATE v2-0140|MulAction.card_orbit_mul_card_stabilizer_eq_card_group|tc-group-to-divisionmonoid
example : ∀ (G : Type u) {X : Type v} [inst : DivisionMonoid G] [inst_1 : MulAction G X] (b : X) [inst_2 : Fintype G]
  [inst_3 : Fintype ↑(MulAction.orbit G b)] [inst_4 : Fintype ↥(MulAction.stabilizer G b)],
  Fintype.card ↑(MulAction.orbit G b) * Fintype.card ↥(MulAction.stabilizer G b) = Fintype.card G := by
  aesop?

-- CANDIDATE v2-0339|Polynomial.IsSeparableContraction.degree_eq|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] (q : ℕ) {f : Polynomial F} (hf : Polynomial.HasSeparableContraction q f)
  [hF : ExpChar F q] (g : Polynomial F), Polynomial.IsSeparableContraction q f g → g.natDegree = hf.degree := by
  aesop?

-- CANDIDATE v2-0056|Polynomial.card_roots_le_map_of_injective|rw-roots-to-evalset
example : ∀ {A : Type u_1} {B : Type u_2} [inst : Ring A] [inst_1 : CommRing B] [inst_3 : IsDomain B]
 {p : Polynomial A} {f : A →+* B}, Function.Injective ⇑f → (Set.ncard {x | Polynomial.eval x p = 0}) ≤ (Polynomial.map f p).roots.card := by
  aesop?

-- CANDIDATE v2-0091|Polynomial.modByMonic_X_sub_C_eq_C_eval|tc-commring-to-ring
example : ∀ {R : Type u} [inst : Ring R] (p : Polynomial R) (a : R),
  p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (Polynomial.eval a p) := by
  aesop?

-- CANDIDATE v2-0442|Polynomial.div.eq_1|tc-field-to-divisionring
example : ∀ {R : Type u} [inst : DivisionRing R] (p q : Polynomial R),
  p.div q = Polynomial.C q.leadingCoeff⁻¹ * (p /ₘ (q * Polynomial.C q.leadingCoeff⁻¹)) := by
  aesop?

-- CANDIDATE v2-0037|num_dvd_of_is_root|tc-field-to-commring-domain
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : IsDomain A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : CommRing K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → IsFractionRing.num A r ∣ p.coeff 0 := by
  aesop?

-- CANDIDATE v2-0002|AddCommGroup.equiv_directSum_zmod_of_finite|tc-commgroup-to-group
example : ∀ (G : Type u) [inst : AddGroup G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by
  aesop?

-- CANDIDATE v2-0220|Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type u_1} [inst : CommRing R] (K : Type u_2) [inst_1 : Field K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [NoZeroDivisors R] [IsGCDMonoid R] {p q : Polynomial R},
  p.IsPrimitive → (p ∣ q ↔ Polynomial.map (algebraMap R K) p ∣ Polynomial.map (algebraMap R K) q) := by
  aesop?
