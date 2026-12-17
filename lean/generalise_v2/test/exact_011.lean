import Mathlib

-- CANDIDATE v2-0166|Irreducible.separable|tc-field-to-commring-domain
example : ∀ {F : Type u} [inst : CommRing F] [CharZero F] {f : Polynomial F}, Irreducible f → f.Separable := by
  exact?

-- CANDIDATE v2-0088|Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk|rw-ideal-twosided
example : ∀ {S : Type u_1} [inst : Ring S] (I : Ideal S) [I.IsTwoSided] {x : S} {n : ℕ},
  n ≠ 0 → (IsUnit ((Ideal.Quotient.mk (I ^ n)) x) ↔ IsUnit ((Ideal.Quotient.mk I) x)) := by
  exact?

-- CANDIDATE v2-0369|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'|tc-field-to-commring-domain
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : Algebra T S] {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      x1 + x2 = -(algebraMap T S) b / (algebraMap T S) a ∧ x1 * x2 = (algebraMap T S) c / (algebraMap T S) a) := by
  exact?

-- CANDIDATE v2-0009|AddCommGroup.equiv_directSum_zmod_of_finite|tc-group-to-monoid
example : ∀ (G : Type u) [inst : AddCommMonoid G] [Finite G],
  ∃ ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by
  exact?

-- CANDIDATE v2-0087|den_dvd_of_is_root|tc-isdomain-to-nozerodivisors
example : ∀ {A : Type u_1} {K : Type u_2} [inst : CommRing A] [inst_1 : NoZeroDivisors A] [inst_2 : UniqueFactorizationMonoid A]
  [inst_3 : Field K] [inst_4 : Algebra A K] [inst_5 : IsFractionRing A K] {p : Polynomial A} {r : K},
  (Polynomial.aeval r) p = 0 → ↑(IsFractionRing.den A r) ∣ p.leadingCoeff := by
  exact?

-- CANDIDATE v2-0084|card_sylow_modEq_one|tc-finite-drop-guarded
example : ∀ (p : ℕ) (G : Type u_1) [inst : Group G] [Fact (Nat.Prime p)] , Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  exact?

-- CANDIDATE v2-0232|Ideal.quotientInfToPiQuotient_surj|tc-finite-drop
example : ∀ {R : Type u_2} [inst : CommRing R] {ι : Type u_3} {I : ι → Ideal R}, Pairwise (Function.onFun IsCoprime I) → Function.Surjective ⇑(Ideal.quotientInfToPiQuotient I) := by
  exact?

-- CANDIDATE v2-0435|Polynomial.degree_pos_of_irreducible|tc-field-to-commring-domain
example : ∀ {R : Type u} [inst : CommRing R] {p : Polynomial R}, Irreducible p → 0 < p.degree := by
  exact?

-- CANDIDATE v2-0001|Polynomial.card_roots|rw-roots-to-evalset
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ↑(Set.ncard {x | Polynomial.eval x p = 0}) ≤ p.degree := by
  exact?

-- CANDIDATE v2-0129|MonoidHom.map_inv|tc-group-to-divisionmonoid
example : ∀ {α : Type u_2} {β : Type u_3} [inst : DivisionMonoid α] [inst_1 : DivisionMonoid β] (f : α →* β) (a : α), f a⁻¹ = (f a)⁻¹ := by
  exact?
