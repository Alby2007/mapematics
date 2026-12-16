import Mathlib

-- @@Polynomial.aeval_primPart_eq_zero|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [inst_1 : NormalizedGCDMonoid R] {S : Type*} [inst_2 : Ring S] [NoZeroDivisors S]
    [inst_4 : Algebra R S] [Module.IsTorsionFree R S] {p : Polynomial R} {s : S},
    p ≠ 0 → (Polynomial.aeval s) p = 0 → (Polynomial.aeval s) p.primPart = 0 := by sorry

-- @@Polynomial.eval₂_primPart_eq_zero|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [inst_1 : NormalizedGCDMonoid R] {S : Type*} [inst_2 : CommSemiring S]
    [NoZeroDivisors S] {f : R →+* S},
    Function.Injective ⇑f →
      ∀ {p : Polynomial R} {s : S}, p ≠ 0 → Polynomial.eval₂ f s p = 0 → Polynomial.eval₂ f s p.primPart = 0 := by sorry

-- @@Polynomial.associated_of_dvd_of_degree_eq|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → p.degree = q.degree → Associated p q := by sorry

-- @@Polynomial.associated_of_dvd_of_natDegree_le|tc-field-to-divisionring
example : ∀ {K : Type*} [inst : DivisionRing K] {p q : Polynomial K}, p ∣ q → q ≠ 0 → q.natDegree ≤ p.natDegree → Associated p q := by sorry

-- @@Polynomial.degree_pos_of_ne_zero_of_nonunit|tc-divisionring-to-ring
example : ∀ {R : Type*} [inst : Ring R] {p : Polynomial R}, p ≠ 0 → ¬IsUnit p → 0 < p.degree := by sorry

-- @@Polynomial.dvd_pow_natDegree_of_aeval_eq_zero|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} {A : Type*} [inst : CommRing R] [inst_1 : CommRing A] [NoZeroDivisors R] [inst_3 : Algebra R A]
    [Nontrivial A] [Module.IsTorsionFree R A] {p : Polynomial R},
    p.Monic →
      ∀ (x y : R) (z : A), (Polynomial.aeval z) p = 0 → z * (algebraMap R A) x = (algebraMap R A) y → x ∣ y ^ p.natDegree := by sorry

-- @@Polynomial.fintypeSubtypeMonicDvd._proof_1|tc-commring-to-ring
example : ∀ {D : Type*} [inst : Ring D] (f : Polynomial D),
    Fintype { g // g.Monic ∧ g ∣ f } = Fintype { g // g.Monic ∧ g ∣ f } := by sorry

-- @@Polynomial.fintypeSubtypeMonicDvd._proof_2|tc-commring-to-ring
example : ∀ {D : Type*} [inst : Ring D] (f : Polynomial D), f ≠ 0 → Associates.mk f ≠ 0 := by sorry

-- @@Polynomial.generalizedEisenstein|tc-field-to-divisionring
example : ∀ {R : Type*} [inst : CommRing R] [IsDomain R] {K : Type*} [inst_2 : DivisionRing K] [inst_3 : Algebra R K]
    {q f : Polynomial R} {p : ℕ},
    Irreducible (Polynomial.map (algebraMap R K) q) →
      q.Monic →
        f.IsPrimitive →
          0 < f.natDegree →
            (algebraMap R K) f.leadingCoeff ≠ 0 →
              Polynomial.map (algebraMap R K) f =
                  Polynomial.C ((algebraMap R K) f.leadingCoeff) * Polynomial.map (algebraMap R K) q ^ p →
                Polynomial.map (Ideal.Quotient.mk (RingHom.ker (algebraMap R K) ^ 2)) (f %ₘ q) ≠ 0 → Irreducible f := by sorry

-- @@_private.Mathlib.RingTheory.Polynomial.Eisenstein.Criterion.0.Polynomial.generalizedEisenstein_aux|tc-field-to-divisionring
example : ∀ {R : Type*} [inst : CommRing R] [IsDomain R] {K : Type*} [inst_2 : DivisionRing K] [inst_3 : Algebra R K]
    {q f g : Polynomial R} {p : ℕ},
    Irreducible (Polynomial.map (algebraMap R K) q) →
      q.Monic →
        (algebraMap R K) f.leadingCoeff ≠ 0 →
          f.IsPrimitive →
            Polynomial.map (algebraMap R K) f =
                Polynomial.C ((algebraMap R K) f.leadingCoeff) * Polynomial.map (algebraMap R K) q ^ p →
              g ∣ f →
                ∃ m r,
                  g = Polynomial.C g.leadingCoeff * q ^ m + r ∧ Polynomial.map (algebraMap R K) r = 0 ∧ (m = 0 → IsUnit g) := by sorry

-- @@Polynomial.generalizedEisenstein|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] [IsDomain R] {K : Type*} [inst_2 : Field K] [inst_3 : Algebra R K]
    {q f : Polynomial R} {p : ℕ},
    Irreducible (Polynomial.map (algebraMap R K) q) →
      q.Monic →
        f.IsPrimitive →
          0 < f.natDegree →
            (algebraMap R K) f.leadingCoeff ≠ 0 →
              Polynomial.map (algebraMap R K) f =
                  Polynomial.C ((algebraMap R K) f.leadingCoeff) * Polynomial.map (algebraMap R K) q ^ p →
                Polynomial.map (Ideal.Quotient.mk (RingHom.ker (algebraMap R K) ^ 2)) (f %ₘ q) ≠ 0 → Irreducible f := by sorry

-- @@_private.Mathlib.RingTheory.Polynomial.Eisenstein.Criterion.0.Polynomial.generalizedEisenstein._simp_1_2|tc-commring-to-ring
example : ∀ {R : Type*} [inst : Ring R] (q p : Polynomial R), p %ₘ q = q.modByMonicHom p := by sorry

-- @@Polynomial.generalizedEisenstein|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [NoZeroDivisors R] {K : Type*} [inst_2 : Field K] [inst_3 : Algebra R K]
    {q f : Polynomial R} {p : ℕ},
    Irreducible (Polynomial.map (algebraMap R K) q) →
      q.Monic →
        f.IsPrimitive →
          0 < f.natDegree →
            (algebraMap R K) f.leadingCoeff ≠ 0 →
              Polynomial.map (algebraMap R K) f =
                  Polynomial.C ((algebraMap R K) f.leadingCoeff) * Polynomial.map (algebraMap R K) q ^ p →
                Polynomial.map (Ideal.Quotient.mk (RingHom.ker (algebraMap R K) ^ 2)) (f %ₘ q) ≠ 0 → Irreducible f := by sorry

-- @@_private.Mathlib.RingTheory.Polynomial.Eisenstein.Criterion.0.Polynomial.generalizedEisenstein_aux|tc-isdomain-to-nozerodivisors
example : ∀ {R : Type*} [inst : CommRing R] [NoZeroDivisors R] {K : Type*} [inst_2 : Field K] [inst_3 : Algebra R K]
    {q f g : Polynomial R} {p : ℕ},
    Irreducible (Polynomial.map (algebraMap R K) q) →
      q.Monic →
        (algebraMap R K) f.leadingCoeff ≠ 0 →
          f.IsPrimitive →
            Polynomial.map (algebraMap R K) f =
                Polynomial.C ((algebraMap R K) f.leadingCoeff) * Polynomial.map (algebraMap R K) q ^ p →
              g ∣ f →
                ∃ m r,
                  g = Polynomial.C g.leadingCoeff * q ^ m + r ∧ Polynomial.map (algebraMap R K) r = 0 ∧ (m = 0 → IsUnit g) := by sorry

-- @@Polynomial.isPrimitive_iff_ne_zero._simp_1|tc-field-to-divisionring
example : ∀ {F : Type*} [inst : DivisionRing F] (p : Polynomial F), p.IsPrimitive = (p ≠ 0) := by sorry
