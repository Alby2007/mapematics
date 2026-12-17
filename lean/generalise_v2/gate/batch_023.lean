import Mathlib

-- CANDIDATE v2-0345|Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → (Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p ↔ q ∣ p) := by sorry

-- CANDIDATE v2-0346|Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → (Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p ↔ q ∣ p) := by sorry

-- CANDIDATE v2-0347|QuotientGroup.eq|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DivisionMonoid α] {s : Subgroup α} {a b : α}, ↑a = ↑b ↔ a⁻¹ * b ∈ s := by sorry

-- CANDIDATE v2-0348|QuotientGroup.eq|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Monoid α] {s : Subgroup α} {a b : α}, ↑a = ↑b ↔ a⁻¹ * b ∈ s := by sorry

-- CANDIDATE v2-0349|Polynomial.aroots_neg|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S]
  (p : Polynomial T), (-p).aroots S = p.aroots S := by sorry

-- CANDIDATE v2-0350|Polynomial.Chebyshev.U_eval_zero|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] (n : ℤ),
  Polynomial.eval 0 (Polynomial.Chebyshev.U R n) = ↑(if Even n then ↑(n / 2).negOnePow else 0) := by sorry

-- CANDIDATE v2-0351|Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p → q ∣ p := by sorry

-- CANDIDATE v2-0352|Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p q : Polynomial R},
  p.Monic → q.Monic → Polynomial.map (algebraMap R K) q ∣ Polynomial.map (algebraMap R K) p → q ∣ p := by sorry

-- CANDIDATE v2-0353|QuotientGroup.eq_class_eq_leftCoset|tc-group-to-divisionmonoid
example : ∀ {α : Type u_1} [inst : DivisionMonoid α] (s : Subgroup α) (g : α), {x | ↑x = ↑g} = g • ↑s := by sorry

-- CANDIDATE v2-0354|QuotientGroup.eq_class_eq_leftCoset|tc-group-to-monoid
example : ∀ {α : Type u_1} [inst : Monoid α] (s : Subgroup α) (g : α), {x | ↑x = ↑g} = g • ↑s := by sorry

-- CANDIDATE v2-0355|Polynomial.aroots_one|tc-isdomain-to-nozerodivisors
example : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : NoZeroDivisors S] [inst_3 : Algebra T S],
  Polynomial.aroots 1 S = 0 := by sorry

-- CANDIDATE v2-0356|Polynomial.Chebyshev.U_eval_zero_of_even|tc-commring-to-ring
example : ∀ (R : Type u_1) [inst : Ring R] {n : ℤ},
  Even n → Polynomial.eval 0 (Polynomial.Chebyshev.U R n) = ↑↑(n / 2).negOnePow := by sorry

-- CANDIDATE v2-0357|Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map|tc-field-to-commring-domain
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : CommRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p : Polynomial R}, p.Monic → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- CANDIDATE v2-0358|Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map|tc-field-to-divisionring
example : ∀ {R : Type u_1} [inst : CommRing R] {K : Type u_2} [inst_1 : DivisionRing K] [inst_2 : Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] {p : Polynomial R}, p.Monic → (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap R K) p)) := by sorry

-- CANDIDATE v2-0359|QuotientGroup.ker_mk'|tc-group-to-divisionmonoid
example : ∀ {G : Type u_1} [inst : DivisionMonoid G] (N : Subgroup G) [nN : N.Normal], (QuotientGroup.mk' N).ker = N := by sorry
