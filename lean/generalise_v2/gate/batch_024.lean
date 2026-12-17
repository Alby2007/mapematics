import Mathlib

-- CANDIDATE v2-0360|QuotientGroup.ker_mk'|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (N : Subgroup G) [nN : N.Normal], (QuotientGroup.mk' N).ker = N := by sorry

-- CANDIDATE v2-0361|Polynomial.aroots_pow|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (p : Polynomial T) (n : ℕ), (p ^ n).aroots S = n • p.aroots S := by sorry

-- CANDIDATE v2-0362|Polynomial.Chebyshev.U_eval_zero_of_odd|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] {n : ℤ}, Odd n → Polynomial.eval 0 (Polynomial.Chebyshev.U R n) = 0 := by sorry

-- CANDIDATE v2-0363|Polynomial.X_sub_C_dvd_derivative_of_X_sub_C_dvd_divByMonic|tc-field-to-commring-domain
example : ∀ {K : Type u_1} [inst : CommRing K] (f : Polynomial K) {a : K},
  Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
    Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by sorry

-- CANDIDATE v2-0364|Polynomial.X_sub_C_dvd_derivative_of_X_sub_C_dvd_divByMonic|tc-field-to-divisionring
example : ∀ {K : Type u_1} [inst : DivisionRing K] (f : Polynomial K) {a : K},
  Polynomial.X - Polynomial.C a ∣ f /ₘ (Polynomial.X - Polynomial.C a) →
    Polynomial.X - Polynomial.C a ∣ Polynomial.derivative f := by sorry

-- CANDIDATE v2-0365|Subgroup.card_mul_index|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (H : Subgroup G), Nat.card ↥H * H.index = Nat.card G := by sorry

-- CANDIDATE v2-0366|Subgroup.card_mul_index|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] (H : Subgroup G), Nat.card ↥H * H.index = Nat.card G := by sorry

-- CANDIDATE v2-0367|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero|tc-isdomain-to-nozerodivisors
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      (algebraMap T S) b = -(algebraMap T S) a * (x1 + x2) ∧ (algebraMap T S) c = (algebraMap T S) a * x1 * x2) := by sorry

-- CANDIDATE v2-0368|Polynomial.Chebyshev.aeval_C|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R') (n : ℤ),
  (Polynomial.aeval x) (Polynomial.Chebyshev.C R n) = Polynomial.eval x (Polynomial.Chebyshev.C R' n) := by sorry

-- CANDIDATE v2-0369|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'|tc-field-to-commring-domain
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : Algebra T S] {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      x1 + x2 = -(algebraMap T S) b / (algebraMap T S) a ∧ x1 * x2 = (algebraMap T S) c / (algebraMap T S) a) := by sorry

-- CANDIDATE v2-0370|Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'|tc-field-to-divisionring
example : ∀ {T : Type u_2} {S : Type u_3} [inst : CommRing T] [inst_1 : DivisionRing S] [inst_2 : Algebra T S] {a b c : T} {x1 x2 : S},
  (algebraMap T S) a ≠ 0 →
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).aroots S = {x1, x2} ↔
      x1 + x2 = -(algebraMap T S) b / (algebraMap T S) a ∧ x1 * x2 = (algebraMap T S) c / (algebraMap T S) a) := by sorry

-- CANDIDATE v2-0371|Subgroup.closure_mono|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] ⦃h k : Set G⦄, h ⊆ k → Subgroup.closure h ≤ Subgroup.closure k := by sorry

-- CANDIDATE v2-0372|Subgroup.closure_mono|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] ⦃h k : Set G⦄, h ⊆ k → Subgroup.closure h ≤ Subgroup.closure k := by sorry

-- CANDIDATE v2-0373|Polynomial.aroots_smul_nonzero|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T} (p : Polynomial T), a ≠ 0 → (a • p).aroots S = p.aroots S := by sorry

-- CANDIDATE v2-0374|Polynomial.Chebyshev.aeval_S|tc-commring-to-ring
example : ∀ {R : Type u_1} {R' : Type u_2} [inst : Ring R] [inst_1 : CommRing R'] [inst_2 : Algebra R R'] (x : R') (n : ℤ),
  (Polynomial.aeval x) (Polynomial.Chebyshev.S R n) = Polynomial.eval x (Polynomial.Chebyshev.S R' n) := by sorry
