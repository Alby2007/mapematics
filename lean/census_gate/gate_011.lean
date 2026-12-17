import Mathlib

-- @@v2-0330|Group.isCyclic_prod_iff|tc-group-to-monoid
example : ∀ {M : Type u_4} {N : Type u_5} [inst : Monoid M] [inst_1 : Group N],
  IsCyclic (M × N) ↔ IsCyclic M ∧ IsCyclic N ∧ (Nat.card M).Coprime (Nat.card N) := by sorry

-- @@v2-0331|Polynomial.aroots_map|tc-isdomain-to-nozerodivisors
example : ∀ (R : Type u) (S : Type v) {T : Type w} [inst : CommRing R] [inst_1 : NoZeroDivisors R] [inst_2 : CommRing T]
  (p : Polynomial T) [inst_3 : CommRing S] [inst_4 : Algebra T S] [inst_5 : Algebra S R] [inst_6 : Algebra T R]
  [IsScalarTower T S R], (Polynomial.map (algebraMap T S) p).aroots R = p.aroots R := by sorry

-- @@v2-0332|Polynomial.Chebyshev.U_eval_neg_one|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval (-1) (Polynomial.Chebyshev.U R n) = ↑↑n.negOnePow * (↑n + 1) := by sorry

-- @@v2-0333|Polynomial.IsRoot.mul_div_eq|tc-field-to-commring-domain
example : ∀ {R : Type u} {a : R} [inst : CommRing R] [IsDomain R] {p : Polynomial R},
  p.IsRoot a → (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by sorry

-- @@v2-0334|Polynomial.IsRoot.mul_div_eq|tc-field-to-divisionring
example : ∀ {R : Type u} {a : R} [inst : DivisionRing R] {p : Polynomial R},
  p.IsRoot a → (Polynomial.X - Polynomial.C a) * (p / (Polynomial.X - Polynomial.C a)) = p := by sorry

-- @@v2-0335|IsCyclic.unique_zpow_zmod|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} {a : α} [inst : DivisionMonoid α] [inst_1 : Fintype α],
  (∀ (x : α), x ∈ Subgroup.zpowers a) → ∀ (x : α), ∃! n, x = a ^ n.val := by sorry

-- @@v2-0336|IsCyclic.unique_zpow_zmod|tc-group-to-monoid
example : ∀ {α : Type u_1} {a : α} [inst : Monoid α] [inst_1 : Fintype α],
  (∀ (x : α), x ∈ Subgroup.zpowers a) → ∀ (x : α), ∃! n, x = a ^ n.val := by sorry

-- @@v2-0337|Polynomial.aroots_monomial|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {a : T},
  a ≠ 0 → ∀ (n : ℕ), ((Polynomial.monomial n) a).aroots S = n • {0} := by sorry

-- @@v2-0339|Polynomial.IsSeparableContraction.degree_eq|tc-field-to-commring-domain
example : ∀ {F : Type u_1} [inst : CommRing F] [IsDomain F] (q : ℕ) {f : Polynomial F} (hf : Polynomial.HasSeparableContraction q f)
  [hF : ExpChar F q] (g : Polynomial F), Polynomial.IsSeparableContraction q f g → g.natDegree = hf.degree := by sorry

-- @@v2-0340|Polynomial.IsSeparableContraction.degree_eq|tc-field-to-divisionring
example : ∀ {F : Type u_1} [inst : DivisionRing F] (q : ℕ) {f : Polynomial F} (hf : Polynomial.HasSeparableContraction q f)
  [hF : ExpChar F q] (g : Polynomial F), Polynomial.IsSeparableContraction q f g → g.natDegree = hf.degree := by sorry

-- @@v2-0341|MonoidHom.ker_eq_bot_iff|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] {M : Type u_6} [inst_1 : MulOneClass M] (f : G →* M),
  f.ker = ⊥ ↔ Function.Injective ⇑f := by sorry

-- @@v2-0342|MonoidHom.ker_eq_bot_iff|tc-group-to-monoid
example : ∀ {G : Type u_1} [inst : Monoid G] {M : Type u_6} [inst_1 : MulOneClass M] (f : G →* M),
  f.ker = ⊥ ↔ Function.Injective ⇑f := by sorry

-- @@v2-0343|Polynomial.aroots_mul|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [NoZeroDivisors T] [inst_2 : CommRing S] [inst_3 : IsDomain S]
  [inst_4 : Algebra T S] [Module.IsTorsionFree T S] {p q : Polynomial T},
  p * q ≠ 0 → (p * q).aroots S = p.aroots S + q.aroots S := by sorry

-- @@v2-0345|Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [IsDomain K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → (Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p ↔ q ∣ p) := by sorry

-- @@v2-0349|Polynomial.aroots_neg|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (p : Polynomial T), (-p).aroots S = p.aroots S := by sorry
