/-
# The stripped family lower bound on the truncated Selberg denominator

Brief 42.  The denominator identity `D(R) = Σ_{n : rad(n) ≤ R} sgH(n)` is
exploited through the family `n = 2^a · 3^b · m` with `gcd(m, 6) = 1`: since
`rad(2^a 3^b m) ≤ 2^[a≥1] 3^[b≥1] · m`, every member with
`m ≤ R / (2^[a≥1] 3^[b≥1])` has `rad(n) ≤ R` however large `a, b` are.
The geometric weights `sgH(2^a) = 2^{-a}`, `sgH(3^b) = (2/3)^b` sum to `1`
and `2`, so the denominator is bounded below by

```
D(R) ≥ C(R) + C(R/2) + 2·C(R/3) + 2·C(R/6),
C(N) = Σ_{m ≤ N, gcd(m,6)=1} sgH(m)   (arguments floored)
```

with no interval machinery.  Because the exponent ranges are unbounded, the
proof passes through finite cutoffs `a, b ≤ A` (the finite-subset power-block
injection) and closes the coefficients by the limit `A → ∞`.
-/
import PsiQ2.SophieGermain.DenominatorRefined
import Mathlib.Tactic

open Finset Real Filter

namespace PsiQ2

noncomputable section

/-! ## The finite-subset power-block injection -/

/-- Any positive `n ≤ M` lies in the power block of its own radical at
exponent `M`: `n ∣ rad(n)^n` and `rad(n)^n ∣ rad(n)^M`. -/
theorem mem_powerBlock_sgRad_of_le {n M : ℕ} (hnpos : 0 < n) (hnM : n ≤ M) :
    n ∈ (sgRad n ^ M).divisors.filter (fun m => sgRad n ∣ m) := by
  have hn0 : n ≠ 0 := ne_of_gt hnpos
  have hrad0 : sgRad n ≠ 0 := ne_of_gt (sgRad_pos n)
  have hn_dvd_rad_pow_self : n ∣ sgRad n ^ n := by
    simpa [sgRad] using Nat.dvd_prod_primeFactors_pow_self hn0
  have hpowle : sgRad n ^ n ∣ sgRad n ^ M := Nat.pow_dvd_pow _ hnM
  refine Finset.mem_filter.mpr ⟨?_, sgRad_dvd n⟩
  exact Nat.mem_divisors.mpr
    ⟨hn_dvd_rad_pow_self.trans hpowle, pow_ne_zero M hrad0⟩

/-- A finite set of positive integers with radicals at most `R` and elements
at most `M` is covered by the power blocks (at exponent `M`) of the squarefree
kernels up to `R`. -/
theorem finset_subset_biUnion_powerBlock (R M : ℕ) (S : Finset ℕ)
    (hSpos : ∀ n ∈ S, 0 < n)
    (hSrad : ∀ n ∈ S, sgRad n ≤ R)
    (hSM : ∀ n ∈ S, n ≤ M) :
    S ⊆ (sgSquarefreeUpto R).biUnion
      (fun d => (d ^ M).divisors.filter (fun n => d ∣ n)) := by
  intro n hn
  have hnpos : 0 < n := hSpos n hn
  have hdle : sgRad n ≤ R := hSrad n hn
  have hdmem : sgRad n ∈ sgSquarefreeUpto R := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨sgRad_pos n, hdle⟩, sgRad_squarefree n⟩
  exact Finset.mem_biUnion.mpr ⟨sgRad n, hdmem,
    mem_powerBlock_sgRad_of_le hnpos (hSM n hn)⟩

/-- The kernel-grouped power-block sums at any exponent `M` are bounded by the
truncated Selberg denominator; the comparison `sgRadPowerSum_le_sgSelbergTerms`
is uniform in the exponent. -/
theorem sum_squarefree_radPowerSum_le_truncatedSelbergDenominator_of_M
    (x z R M : ℕ) (hz : R ≤ z) :
    (∑ d ∈ sgSquarefreeUpto R, sgRadPowerSum M d) ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  rw [truncatedSelbergDenominator_eq_sum_squarefree x z R hz]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdata := Finset.mem_filter.mp hd
  have hsq : Squarefree d := hdata.2
  have hdle : d ≤ R := (Finset.mem_Icc.mp hdata.1).2
  exact sgRadPowerSum_le_sgSelbergTerms M x z
    (dvd_primorial_of_squarefree_le hsq (hdle.trans hz))

/-- The finite-subset lower bound: any finite set `S` of positive integers
whose radicals are at most `R` has its `sgH` sum bounded by the truncated
Selberg denominator.  `M` is any uniform bound on the elements of `S`; the
power blocks at exponent `M` are pairwise disjoint across distinct squarefree
kernels.  This generalises `sum_sgH_Icc_le_truncatedSelbergDenominator`, which
takes `S = {n ≤ R}`. -/
theorem sum_sgH_finset_le_truncatedSelbergDenominator
    (x z R M : ℕ) (hz : R ≤ z) (S : Finset ℕ)
    (hSpos : ∀ n ∈ S, 0 < n)
    (hSrad : ∀ n ∈ S, sgRad n ≤ R)
    (hSM : ∀ n ∈ S, n ≤ M) :
    ∑ n ∈ S, sgH n ≤ truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  -- use the exponent `max M 1`, which is never zero, so the power blocks are
  -- disjoint even when `S` is empty or `M = 0`
  set M' := max M 1 with hM'def
  have hM'0 : M' ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  have hSM' : ∀ n ∈ S, n ≤ M' := fun n hn =>
    (hSM n hn).trans (le_max_left M 1)
  let block : ℕ → Finset ℕ := fun d => (d ^ M').divisors.filter (fun n => d ∣ n)
  have hpair : (↑(sgSquarefreeUpto R) : Set ℕ).PairwiseDisjoint block := by
    intro d hd e he hne
    have hddata := Finset.mem_filter.mp hd
    have hedata := Finset.mem_filter.mp he
    exact disjoint_powerBlock_of_ne hM'0
      (ne_of_gt (Finset.mem_Icc.mp hddata.1).1)
      (ne_of_gt (Finset.mem_Icc.mp hedata.1).1)
      hddata.2 hedata.2 hne
  calc
    (∑ n ∈ S, sgH n) ≤
        ∑ n ∈ (sgSquarefreeUpto R).biUnion block, sgH n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (finset_subset_biUnion_powerBlock R M' S hSpos hSrad hSM')
        (fun i _ _ => sgH_nonneg i)
    _ = ∑ d ∈ sgSquarefreeUpto R, ∑ n ∈ block d, sgH n :=
        Finset.sum_biUnion hpair
    _ = ∑ d ∈ sgSquarefreeUpto R, sgRadPowerSum M' d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rfl
    _ ≤ truncatedSelbergDenominator (sgBoundingSieve x z) R :=
        sum_squarefree_radPowerSum_le_truncatedSelbergDenominator_of_M
          x z R M' hz

/-! ## Prime-power weights -/

/-- The weight of a power of two: `sgH(2^a) = 2^{-a}`. -/
theorem sgH_two_pow (a : ℕ) : sgH (2 ^ a) = (1 / 2 : ℝ) ^ a := by
  induction a with
  | zero => simp [sgH_one]
  | succ k ih =>
    have h1 : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := by ring
    rw [h1, sgH_mul_of_ne_zero (pow_ne_zero k (by norm_num)) (by norm_num),
      sgH_two, ih, pow_succ]

/-- The weight of a power of three: `sgH(3^b) = (2/3)^b`. -/
theorem sgH_three_pow (b : ℕ) : sgH (3 ^ b) = (2 / 3 : ℝ) ^ b := by
  induction b with
  | zero => simp [sgH_one]
  | succ k ih =>
    have h1 : (3 : ℕ) ^ (k + 1) = 3 ^ k * 3 := by ring
    rw [h1, sgH_mul_of_ne_zero (pow_ne_zero k (by norm_num)) (by norm_num),
      sgH_three, ih, pow_succ]

/-! ## Unique factorisation for the family elements -/

/-- The exponent of `2` in a family element `2^a · 3^b · m` with `m` odd. -/
theorem fam_factorization_two (a b m : ℕ) (hm2 : ¬ 2 ∣ m) :
    (2 ^ a * 3 ^ b * m).factorization 2 = a := by
  have hm0 : m ≠ 0 := fun h => hm2 (h.symm ▸ dvd_zero 2)
  have h3b0 : (3 ^ b).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    have hh := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdiv
    norm_num at hh
  have hmf0 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hm2
  have h1 : (2 ^ a * 3 ^ b * m) = (2 ^ a) * ((3 ^ b) * m) := by ring
  rw [h1, Nat.factorization_mul (pow_ne_zero a (by norm_num))
    (mul_ne_zero (pow_ne_zero b (by norm_num)) hm0)]
  rw [Nat.factorization_mul (pow_ne_zero b (by norm_num)) hm0]
  simp only [Finsupp.add_apply]
  rw [h3b0, hmf0]
  have h2pow : (2 ^ a).factorization 2 = a := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    simp
  rw [h2pow]
  simp

/-- The exponent of `3` in a family element `2^a · 3^b · m` with `m` coprime
to `3`. -/
theorem fam_factorization_three (a b m : ℕ) (hm3 : ¬ 3 ∣ m) :
    (2 ^ a * 3 ^ b * m).factorization 3 = b := by
  have hm0 : m ≠ 0 := fun h => hm3 (h.symm ▸ dvd_zero 3)
  have h2a0 : (2 ^ a).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    have hh := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdiv
    norm_num at hh
  have hmf0 : m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hm3
  have h1 : (2 ^ a * 3 ^ b * m) = (3 ^ b) * ((2 ^ a) * m) := by ring
  rw [h1, Nat.factorization_mul (pow_ne_zero b (by norm_num))
    (mul_ne_zero (pow_ne_zero a (by norm_num)) hm0)]
  rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hm0]
  simp only [Finsupp.add_apply]
  rw [h2a0, hmf0]
  have h3pow : (3 ^ b).factorization 3 = b := by
    rw [Nat.Prime.factorization_pow Nat.prime_three]
    simp
  rw [h3pow]
  simp

/-- Unique factorisation on the family index set: the parameters `(a, b, m)`
with `m` coprime to `6` are recovered from the product `2^a · 3^b · m`. -/
theorem fam_inj_of_coprime {a1 b1 m1 a2 b2 m2 : ℕ}
    (h1c : m1.Coprime 6) (h2c : m2.Coprime 6)
    (h : 2 ^ a1 * 3 ^ b1 * m1 = 2 ^ a2 * 3 ^ b2 * m2) :
    a1 = a2 ∧ b1 = b2 ∧ m1 = m2 := by
  have hdvd1 : ¬ 2 ∣ m1 := by
    intro hd
    have : 2 ∣ 6 := by norm_num
    have hgcd : 2 ∣ m1.gcd 6 := Nat.dvd_gcd hd this
    rw [(Nat.coprime_iff_gcd_eq_one.mp h1c)] at hgcd
    norm_num at hgcd
  have hdvd2 : ¬ 2 ∣ m2 := by
    intro hd
    have : 2 ∣ 6 := by norm_num
    have hgcd : 2 ∣ m2.gcd 6 := Nat.dvd_gcd hd this
    rw [(Nat.coprime_iff_gcd_eq_one.mp h2c)] at hgcd
    norm_num at hgcd
  have hdvd13 : ¬ 3 ∣ m1 := by
    intro hd
    have : 3 ∣ 6 := by norm_num
    have hgcd : 3 ∣ m1.gcd 6 := Nat.dvd_gcd hd this
    rw [(Nat.coprime_iff_gcd_eq_one.mp h1c)] at hgcd
    norm_num at hgcd
  have hdvd23 : ¬ 3 ∣ m2 := by
    intro hd
    have : 3 ∣ 6 := by norm_num
    have hgcd : 3 ∣ m2.gcd 6 := Nat.dvd_gcd hd this
    rw [(Nat.coprime_iff_gcd_eq_one.mp h2c)] at hgcd
    norm_num at hgcd
  have ha : a1 = a2 := by
    have hh1 := fam_factorization_two a1 b1 m1 hdvd1
    have hh2 := fam_factorization_two a2 b2 m2 hdvd2
    rw [h] at hh1
    rw [hh2] at hh1
    exact hh1.symm
  have hb : b1 = b2 := by
    have hh1 := fam_factorization_three a1 b1 m1 hdvd13
    have hh2 := fam_factorization_three a2 b2 m2 hdvd23
    rw [h] at hh1
    rw [hh2] at hh1
    exact hh1.symm
  have hm : m1 = m2 := by
    rw [ha, hb] at h
    have hpos : 0 < 2 ^ a2 * 3 ^ b2 := by positivity
    exact Nat.mul_left_cancel hpos h
  exact ⟨ha, hb, hm⟩


/-! ## The four subfamilies -/

/-- Members of `sgCop6Upto` are not divisible by `2`. -/
theorem not_dvd_two_of_coprime6 {m : ℕ} (hm : m.Coprime 6) : ¬ 2 ∣ m := by
  intro hd
  have h6 : 2 ∣ 6 := by norm_num
  have hgcd : 2 ∣ m.gcd 6 := Nat.dvd_gcd hd h6
  rw [(Nat.coprime_iff_gcd_eq_one.mp hm)] at hgcd
  norm_num at hgcd

/-- Members of `sgCop6Upto` are not divisible by `3`. -/
theorem not_dvd_three_of_coprime6 {m : ℕ} (hm : m.Coprime 6) : ¬ 3 ∣ m := by
  intro hd
  have h6 : 3 ∣ 6 := by norm_num
  have hgcd : 3 ∣ m.gcd 6 := Nat.dvd_gcd hd h6
  rw [(Nat.coprime_iff_gcd_eq_one.mp hm)] at hgcd
  norm_num at hgcd

/-- Three does not divide a power of two. -/
theorem not_dvd_three_two_pow (a : ℕ) : ¬ 3 ∣ 2 ^ a := by
  intro hd
  have hh := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
  norm_num at hh

/-- Two does not divide a power of three. -/
theorem not_dvd_two_three_pow (b : ℕ) : ¬ 2 ∣ 3 ^ b := by
  intro hd
  have hh := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
  norm_num at hh

/-- The `a = 0, b = 0` subfamily: the coprime-to-`6` integers up to `R`
themselves. -/
def sgFamOne (R : ℕ) : Finset ℕ := sgCop6Upto R

/-- The `a ≥ 1, b = 0` subfamily: elements `2^a · m` with `1 ≤ a ≤ A` and
`m ∈ sgCop6Upto (R / 2)`. -/
def sgFamTwo (A R : ℕ) : Finset ℕ :=
  ((Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 2)).image (fun p => 2 ^ p.1 * p.2)

/-- The `a = 0, b ≥ 1` subfamily: elements `3^b · m` with `1 ≤ b ≤ A` and
`m ∈ sgCop6Upto (R / 3)`. -/
def sgFamThree (A R : ℕ) : Finset ℕ :=
  ((Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 3)).image (fun p => 3 ^ p.1 * p.2)

/-- The `a ≥ 1, b ≥ 1` subfamily: elements `2^a · 3^b · m` with
`1 ≤ a, b ≤ A` and `m ∈ sgCop6Upto (R / 6)`. -/
def sgFamFour (A R : ℕ) : Finset ℕ :=
  (((Finset.Ico 1 (A + 1)) ×ˢ (Finset.Ico 1 (A + 1))) ×ˢ sgCop6Upto (R / 6)).image
    (fun p => 2 ^ p.1.1 * 3 ^ p.1.2 * p.2)

/-- The stripped family at exponent cutoff `A`: the disjoint union of the
four subfamilies.  This is the explicit form of the set `S_A(R)` of the
derivation: `{2^a 3^b m : 0 ≤ a, b ≤ A, m ∈ sgCop6Upto (R / 2^[a≥1]3^[b≥1])}`. -/
def sgFamily (A R : ℕ) : Finset ℕ :=
  sgFamOne R ∪ sgFamTwo A R ∪ sgFamThree A R ∪ sgFamFour A R

/-! ### Divisibility behaviour of the subfamilies -/

/-- Members of `sgFamTwo` are even. -/
theorem dvd_two_of_mem_famTwo {A R n : ℕ} (hn : n ∈ sgFamTwo A R) : 2 ∣ n := by
  simp only [sgFamTwo, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨a, m⟩, ⟨ha, hm⟩, rfl⟩ := hn
  have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (ne_of_gt ha1)
  exact h2a.mul_right m

/-- Members of `sgFamTwo` are not divisible by `3`. -/
theorem not_dvd_three_of_mem_famTwo {A R n : ℕ} (hn : n ∈ sgFamTwo A R) : ¬ 3 ∣ n := by
  simp only [sgFamTwo, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨a, m⟩, ⟨ha, hm⟩, rfl⟩ := hn
  have hcop := sgCop6Upto_coprime hm
  intro hd
  have h3prime : Nat.Prime 3 := Nat.prime_three
  rcases (Nat.Prime.dvd_mul h3prime).mp hd with h2a | hm3
  · exact not_dvd_three_two_pow a h2a
  · exact not_dvd_three_of_coprime6 hcop hm3

/-- Members of `sgFamThree` are odd. -/
theorem not_dvd_two_of_mem_famThree {A R n : ℕ} (hn : n ∈ sgFamThree A R) : ¬ 2 ∣ n := by
  simp only [sgFamThree, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨b, m⟩, ⟨hb, hm⟩, rfl⟩ := hn
  have hcop := sgCop6Upto_coprime hm
  intro hd
  have h2prime : Nat.Prime 2 := Nat.prime_two
  rcases (Nat.Prime.dvd_mul h2prime).mp hd with h3b | hm2
  · exact not_dvd_two_three_pow b h3b
  · exact not_dvd_two_of_coprime6 hcop hm2

/-- Members of `sgFamThree` are divisible by `3`. -/
theorem dvd_three_of_mem_famThree {A R n : ℕ} (hn : n ∈ sgFamThree A R) : 3 ∣ n := by
  simp only [sgFamThree, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨b, m⟩, ⟨hb, hm⟩, rfl⟩ := hn
  have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
  have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (ne_of_gt hb1)
  exact h3b.mul_right m

/-- Members of `sgFamFour` are even. -/
theorem dvd_two_of_mem_famFour {A R n : ℕ} (hn : n ∈ sgFamFour A R) : 2 ∣ n := by
  simp only [sgFamFour, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨⟨a, b⟩, m⟩, ⟨⟨ha, hb⟩, hm⟩, rfl⟩ := hn
  show 2 ∣ 2 ^ a * 3 ^ b * m
  have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (ne_of_gt ha1)
  have h1 : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left h2a (3 ^ b)
  exact dvd_mul_of_dvd_left h1 m

/-- Members of `sgFamFour` are divisible by `3`. -/
theorem dvd_three_of_mem_famFour {A R n : ℕ} (hn : n ∈ sgFamFour A R) : 3 ∣ n := by
  simp only [sgFamFour, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨⟨a, b⟩, m⟩, ⟨⟨ha, hb⟩, hm⟩, rfl⟩ := hn
  show 3 ∣ 2 ^ a * 3 ^ b * m
  have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
  have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (ne_of_gt hb1)
  have h1 : 3 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_right h3b (2 ^ a)
  exact dvd_mul_of_dvd_left h1 m

/-! ### Pairwise disjointness -/

theorem disjoint_famOne_famTwo (A R : ℕ) :
    Disjoint (sgFamOne R) (sgFamTwo A R) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  have hcop : n.Coprime 6 := sgCop6Upto_coprime hn1
  exact not_dvd_two_of_coprime6 hcop (dvd_two_of_mem_famTwo hn2)

theorem disjoint_famOne_famThree (A R : ℕ) :
    Disjoint (sgFamOne R) (sgFamThree A R) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn3
  have hcop : n.Coprime 6 := sgCop6Upto_coprime hn1
  exact not_dvd_three_of_coprime6 hcop (dvd_three_of_mem_famThree hn3)

theorem disjoint_famOne_famFour (A R : ℕ) :
    Disjoint (sgFamOne R) (sgFamFour A R) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn4
  have hcop : n.Coprime 6 := sgCop6Upto_coprime hn1
  exact not_dvd_two_of_coprime6 hcop (dvd_two_of_mem_famFour hn4)

theorem disjoint_famTwo_famThree (A R : ℕ) :
    Disjoint (sgFamTwo A R) (sgFamThree A R) := by
  rw [Finset.disjoint_left]
  intro n hn2 hn3
  exact not_dvd_two_of_mem_famThree hn3 (dvd_two_of_mem_famTwo hn2)

theorem disjoint_famTwo_famFour (A R : ℕ) :
    Disjoint (sgFamTwo A R) (sgFamFour A R) := by
  rw [Finset.disjoint_left]
  intro n hn2 hn4
  exact not_dvd_three_of_mem_famTwo hn2 (dvd_three_of_mem_famFour hn4)

theorem disjoint_famThree_famFour (A R : ℕ) :
    Disjoint (sgFamThree A R) (sgFamFour A R) := by
  rw [Finset.disjoint_left]
  intro n hn3 hn4
  exact not_dvd_two_of_mem_famThree hn3 (dvd_two_of_mem_famFour hn4)


/-! ### Geometric weight sums -/

/-- The truncated geometric sum of inverse powers of two:
`Σ_{a=1}^A 2^{-a} = 1 - 2^{-A}`. -/
theorem geom_half_sum (A : ℕ) :
    ∑ a ∈ Finset.Ico 1 (A + 1), (1 / 2 : ℝ) ^ a = 1 - (1 / 2) ^ A := by
  induction A with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hh : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k * (1 / 2) := pow_succ _ _
    rw [hh]
    ring

/-- The truncated geometric sum of powers of two-thirds:
`Σ_{b=1}^A (2/3)^b = 2(1 - (2/3)^A)`. -/
theorem geom_twothirds_sum (A : ℕ) :
    ∑ b ∈ Finset.Ico 1 (A + 1), (2 / 3 : ℝ) ^ b = 2 * (1 - (2 / 3) ^ A) := by
  induction A with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hh : (2 / 3 : ℝ) ^ (k + 1) = (2 / 3) ^ k * (2 / 3) := pow_succ _ _
    rw [hh]
    ring

/-! ### The exact sums over the subfamilies -/

/-- The sum over the `a = 0, b = 0` subfamily is `C(R)`. -/
theorem sum_sgH_famOne (R : ℕ) :
    ∑ n ∈ sgFamOne R, sgH n = sgHCop6Sum R := rfl

/-- The sum over the `a ≥ 1, b = 0` subfamily factors through the geometric
weights: the inner sum over `m` contributes `sgHCop6Sum (R / 2)` and the
exponents contribute `Σ_{a=1}^A 2^{-a}`.  Uses `sgH_prime_pow` through
`sgH_two_pow` and the complete multiplicativity of `sgH`. -/
theorem sum_sgH_famTwo (A R : ℕ) :
    ∑ n ∈ sgFamTwo A R, sgH n =
      (∑ a ∈ Finset.Ico 1 (A + 1), (1 / 2 : ℝ) ^ a) * sgHCop6Sum (R / 2) := by
  unfold sgFamTwo
  have hinj : ∀ x ∈ (Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 2),
      ∀ y ∈ (Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 2),
      2 ^ x.1 * x.2 = 2 ^ y.1 * y.2 → x = y := by
    intro x hx y hy h
    have hcx := sgCop6Upto_coprime (Finset.mem_product.mp hx).2
    have hcy := sgCop6Upto_coprime (Finset.mem_product.mp hy).2
    have h1 : 2 ^ x.1 * 3 ^ (0 : ℕ) * x.2 = 2 ^ y.1 * 3 ^ (0 : ℕ) * y.2 := by
      simpa using h
    have hinj' := fam_inj_of_coprime hcx hcy h1
    exact Prod.ext hinj'.1 hinj'.2.2
  rw [Finset.sum_image hinj]
  have hterm : ∀ p ∈ (Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 2),
      sgH (2 ^ p.1 * p.2) = (1 / 2 : ℝ) ^ p.1 * sgH p.2 := by
    intro p hp
    have hmpos : 0 < p.2 := sgCop6Upto_pos (Finset.mem_product.mp hp).2
    rw [sgH_mul_of_ne_zero (pow_ne_zero p.1 (by norm_num)) (ne_of_gt hmpos),
      sgH_two_pow]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_product]
  rw [← Finset.sum_mul_sum]
  rfl

/-- The sum over the `a = 0, b ≥ 1` subfamily: the exponents contribute
`Σ_{b=1}^A (2/3)^b`. -/
theorem sum_sgH_famThree (A R : ℕ) :
    ∑ n ∈ sgFamThree A R, sgH n =
      (∑ b ∈ Finset.Ico 1 (A + 1), (2 / 3 : ℝ) ^ b) * sgHCop6Sum (R / 3) := by
  unfold sgFamThree
  have hinj : ∀ x ∈ (Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 3),
      ∀ y ∈ (Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 3),
      3 ^ x.1 * x.2 = 3 ^ y.1 * y.2 → x = y := by
    intro x hx y hy h
    have hcx := sgCop6Upto_coprime (Finset.mem_product.mp hx).2
    have hcy := sgCop6Upto_coprime (Finset.mem_product.mp hy).2
    have h1 : 2 ^ (0 : ℕ) * 3 ^ x.1 * x.2 = 2 ^ (0 : ℕ) * 3 ^ y.1 * y.2 := by
      simpa using h
    have hinj' := fam_inj_of_coprime hcx hcy h1
    exact Prod.ext hinj'.2.1 hinj'.2.2
  rw [Finset.sum_image hinj]
  have hterm : ∀ p ∈ (Finset.Ico 1 (A + 1)) ×ˢ sgCop6Upto (R / 3),
      sgH (3 ^ p.1 * p.2) = (2 / 3 : ℝ) ^ p.1 * sgH p.2 := by
    intro p hp
    have hmpos : 0 < p.2 := sgCop6Upto_pos (Finset.mem_product.mp hp).2
    rw [sgH_mul_of_ne_zero (pow_ne_zero p.1 (by norm_num)) (ne_of_gt hmpos),
      sgH_three_pow]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_product]
  rw [← Finset.sum_mul_sum]
  rfl

/-- The sum over the `a ≥ 1, b ≥ 1` subfamily factors into the product of the
two geometric sums times `sgHCop6Sum (R / 6)`. -/
theorem sum_sgH_famFour (A R : ℕ) :
    ∑ n ∈ sgFamFour A R, sgH n =
      (∑ a ∈ Finset.Ico 1 (A + 1), (1 / 2 : ℝ) ^ a) *
        (∑ b ∈ Finset.Ico 1 (A + 1), (2 / 3 : ℝ) ^ b) * sgHCop6Sum (R / 6) := by
  unfold sgFamFour
  have hinj : ∀ x ∈ ((Finset.Ico 1 (A + 1)) ×ˢ (Finset.Ico 1 (A + 1))) ×ˢ
      sgCop6Upto (R / 6),
      ∀ y ∈ ((Finset.Ico 1 (A + 1)) ×ˢ (Finset.Ico 1 (A + 1))) ×ˢ
      sgCop6Upto (R / 6),
      2 ^ x.1.1 * 3 ^ x.1.2 * x.2 = 2 ^ y.1.1 * 3 ^ y.1.2 * y.2 → x = y := by
    intro x hx y hy h
    have hcx := sgCop6Upto_coprime (Finset.mem_product.mp hx).2
    have hcy := sgCop6Upto_coprime (Finset.mem_product.mp hy).2
    have hinj' := fam_inj_of_coprime hcx hcy h
    have h1 : x.1.1 = y.1.1 := hinj'.1
    have h2 : x.1.2 = y.1.2 := hinj'.2.1
    have h3 : x.2 = y.2 := hinj'.2.2
    exact Prod.ext (Prod.ext h1 h2) h3
  rw [Finset.sum_image hinj]
  have hterm : ∀ p ∈ ((Finset.Ico 1 (A + 1)) ×ˢ (Finset.Ico 1 (A + 1))) ×ˢ
      sgCop6Upto (R / 6),
      sgH (2 ^ p.1.1 * 3 ^ p.1.2 * p.2) =
        ((1 / 2 : ℝ) ^ p.1.1 * (2 / 3) ^ p.1.2) * sgH p.2 := by
    intro p hp
    have hmpos : 0 < p.2 := sgCop6Upto_pos (Finset.mem_product.mp hp).2
    have h2a : 2 ^ p.1.1 ≠ 0 := pow_ne_zero p.1.1 (by norm_num)
    have h3b : 3 ^ p.1.2 ≠ 0 := pow_ne_zero p.1.2 (by norm_num)
    have hsplit : sgH (2 ^ p.1.1 * 3 ^ p.1.2 * p.2) =
        sgH (2 ^ p.1.1) * sgH (3 ^ p.1.2) * sgH p.2 := by
      rw [sgH_mul_of_ne_zero (mul_ne_zero h2a h3b) (ne_of_gt hmpos),
        sgH_mul_of_ne_zero h2a h3b]
    rw [hsplit, sgH_two_pow, sgH_three_pow]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  rfl


/-! ### Exact radicals of the family elements -/

/-- The radical of `2^a · m` with `a ≥ 1` and `m` odd is exactly `2 · rad(m)`:
the prime factors are `{2} ∪ primeFactors(m)`. -/
theorem sgRad_two_pow_mul (a m : ℕ) (ha : 0 < a) (hmpos : 0 < m) (hm2 : ¬ 2 ∣ m) :
    sgRad (2 ^ a * m) = 2 * sgRad m := by
  have hm0 : m ≠ 0 := ne_of_gt hmpos
  have hp2 : (2 ^ a).primeFactors = {2} := by
    rw [Nat.primeFactors_pow 2 (ne_of_gt ha)]
    exact Nat.Prime.primeFactors Nat.prime_two
  have hpf : (2 ^ a * m).primeFactors = (2 ^ a).primeFactors ∪ m.primeFactors :=
    Nat.primeFactors_mul (pow_ne_zero a (by norm_num)) hm0
  have h2notin : 2 ∉ m.primeFactors := by
    intro hin
    have hdvd := Nat.dvd_of_mem_primeFactors hin
    exact hm2 hdvd
  unfold sgRad
  rw [hpf, hp2]
  rw [Finset.prod_union (Finset.disjoint_singleton_left.mpr h2notin)]
  simp

/-- The radical of `3^b · m` with `b ≥ 1` and `m` coprime to `3` is exactly
`3 · rad(m)`. -/
theorem sgRad_three_pow_mul (b m : ℕ) (hb : 0 < b) (hmpos : 0 < m) (hm3 : ¬ 3 ∣ m) :
    sgRad (3 ^ b * m) = 3 * sgRad m := by
  have hm0 : m ≠ 0 := ne_of_gt hmpos
  have hp3 : (3 ^ b).primeFactors = {3} := by
    rw [Nat.primeFactors_pow 3 (ne_of_gt hb)]
    exact Nat.Prime.primeFactors Nat.prime_three
  have hpf : (3 ^ b * m).primeFactors = (3 ^ b).primeFactors ∪ m.primeFactors :=
    Nat.primeFactors_mul (pow_ne_zero b (by norm_num)) hm0
  have h3notin : 3 ∉ m.primeFactors := by
    intro hin
    have hdvd := Nat.dvd_of_mem_primeFactors hin
    exact hm3 hdvd
  unfold sgRad
  rw [hpf, hp3]
  rw [Finset.prod_union (Finset.disjoint_singleton_left.mpr h3notin)]
  simp

/-- The radical of `2^a · 3^b · m` with `a, b ≥ 1` and `m` coprime to `6` is
exactly `6 · rad(m)`. -/
theorem sgRad_two_pow_three_pow_mul (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hmpos : 0 < m) (hm2 : ¬ 2 ∣ m) (hm3 : ¬ 3 ∣ m) :
    sgRad (2 ^ a * 3 ^ b * m) = 6 * sgRad m := by
  have hm0 : m ≠ 0 := ne_of_gt hmpos
  have h3pos : 0 < 3 ^ b * m := by positivity
  have hnot2 : ¬ 2 ∣ 3 ^ b * m := by
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h3b | h2m
    · exact not_dvd_two_three_pow b h3b
    · exact hm2 h2m
  have hsplit : (2 ^ a * 3 ^ b * m) = 2 ^ a * (3 ^ b * m) := by ring
  rw [hsplit, sgRad_two_pow_mul a (3 ^ b * m) ha h3pos hnot2,
    sgRad_three_pow_mul b m hb hmpos hm3]
  ring

/-! ### Radical and size bounds for family members -/

/-- Every member of the `a = 0, b = 0` subfamily has radical at most `R`. -/
theorem sgRad_le_of_mem_famOne {R n : ℕ} (hn : n ∈ sgFamOne R) : sgRad n ≤ R := by
  have hpos : 0 < n := sgCop6Upto_pos hn
  have hle : n ≤ R := sgCop6Upto_le hn
  exact (sgRad_le_of_pos hpos).trans hle

/-- Every member of the `a ≥ 1, b = 0` subfamily has radical at most `R`:
`rad(2^a m) = 2 rad(m) ≤ 2m ≤ 2·⌊R/2⌋ ≤ R`. -/
theorem sgRad_le_of_mem_famTwo {A R n : ℕ} (hn : n ∈ sgFamTwo A R) : sgRad n ≤ R := by
  simp only [sgFamTwo, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨a, m⟩, ⟨ha, hm⟩, rfl⟩ := hn
  show sgRad (2 ^ a * m) ≤ R
  have ha1 : 0 < a := Finset.mem_Ico.mp ha |>.1
  have hmpos : 0 < m := sgCop6Upto_pos hm
  have hm2 : ¬ 2 ∣ m := not_dvd_two_of_coprime6 (sgCop6Upto_coprime hm)
  have hmle : m ≤ R / 2 := sgCop6Upto_le hm
  rw [sgRad_two_pow_mul a m ha1 hmpos hm2]
  have h1 : sgRad m ≤ m := sgRad_le_of_pos hmpos
  have h2 : 2 * (R / 2) ≤ R := Nat.mul_div_le R 2
  calc 2 * sgRad m ≤ 2 * m := Nat.mul_le_mul_left 2 h1
    _ ≤ 2 * (R / 2) := Nat.mul_le_mul_left 2 hmle
    _ ≤ R := h2

/-- Every member of the `a = 0, b ≥ 1` subfamily has radical at most `R`. -/
theorem sgRad_le_of_mem_famThree {A R n : ℕ} (hn : n ∈ sgFamThree A R) :
    sgRad n ≤ R := by
  simp only [sgFamThree, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨b, m⟩, ⟨hb, hm⟩, rfl⟩ := hn
  show sgRad (3 ^ b * m) ≤ R
  have hb1 : 0 < b := Finset.mem_Ico.mp hb |>.1
  have hmpos : 0 < m := sgCop6Upto_pos hm
  have hm3 : ¬ 3 ∣ m := not_dvd_three_of_coprime6 (sgCop6Upto_coprime hm)
  have hmle : m ≤ R / 3 := sgCop6Upto_le hm
  rw [sgRad_three_pow_mul b m hb1 hmpos hm3]
  have h1 : sgRad m ≤ m := sgRad_le_of_pos hmpos
  have h2 : 3 * (R / 3) ≤ R := Nat.mul_div_le R 3
  calc 3 * sgRad m ≤ 3 * m := Nat.mul_le_mul_left 3 h1
    _ ≤ 3 * (R / 3) := Nat.mul_le_mul_left 3 hmle
    _ ≤ R := h2

/-- Every member of the `a ≥ 1, b ≥ 1` subfamily has radical at most `R`:
`rad(2^a 3^b m) = 6 rad(m) ≤ 6m ≤ 6·⌊R/6⌋ ≤ R`. -/
theorem sgRad_le_of_mem_famFour {A R n : ℕ} (hn : n ∈ sgFamFour A R) : sgRad n ≤ R := by
  simp only [sgFamFour, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨⟨a, b⟩, m⟩, ⟨⟨ha, hb⟩, hm⟩, rfl⟩ := hn
  show sgRad (2 ^ a * 3 ^ b * m) ≤ R
  have ha1 : 0 < a := Finset.mem_Ico.mp ha |>.1
  have hb1 : 0 < b := Finset.mem_Ico.mp hb |>.1
  have hmpos : 0 < m := sgCop6Upto_pos hm
  have hcop := sgCop6Upto_coprime hm
  have hm2 : ¬ 2 ∣ m := not_dvd_two_of_coprime6 hcop
  have hm3 : ¬ 3 ∣ m := not_dvd_three_of_coprime6 hcop
  have hmle : m ≤ R / 6 := sgCop6Upto_le hm
  rw [sgRad_two_pow_three_pow_mul a b m ha1 hb1 hmpos hm2 hm3]
  have h1 : sgRad m ≤ m := sgRad_le_of_pos hmpos
  have h2 : 6 * (R / 6) ≤ R := Nat.mul_div_le R 6
  calc 6 * sgRad m ≤ 6 * m := Nat.mul_le_mul_left 6 h1
    _ ≤ 6 * (R / 6) := Nat.mul_le_mul_left 6 hmle
    _ ≤ R := h2


/-! ### Positivity and size of family members -/

/-- Every member of `sgFamTwo` is positive. -/
theorem pos_of_mem_famTwo {A R n : ℕ} (hn : n ∈ sgFamTwo A R) : 0 < n := by
  simp only [sgFamTwo, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨a, m⟩, ⟨ha, hm⟩, rfl⟩ := hn
  have hmpos : 0 < m := sgCop6Upto_pos hm
  positivity

/-- Every member of `sgFamThree` is positive. -/
theorem pos_of_mem_famThree {A R n : ℕ} (hn : n ∈ sgFamThree A R) : 0 < n := by
  simp only [sgFamThree, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨b, m⟩, ⟨hb, hm⟩, rfl⟩ := hn
  have hmpos : 0 < m := sgCop6Upto_pos hm
  positivity

/-- Every member of `sgFamFour` is positive. -/
theorem pos_of_mem_famFour {A R n : ℕ} (hn : n ∈ sgFamFour A R) : 0 < n := by
  simp only [sgFamFour, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨⟨a, b⟩, m⟩, ⟨⟨ha, hb⟩, hm⟩, rfl⟩ := hn
  show 0 < 2 ^ a * 3 ^ b * m
  have hmpos : 0 < m := sgCop6Upto_pos hm
  positivity

/-- Every member of `sgFamOne` is at most `6 ^ A * R`. -/
theorem famOne_le_of_mem {A R n : ℕ} (hn : n ∈ sgFamOne R) : n ≤ 6 ^ A * R := by
  have hle : n ≤ R := sgCop6Upto_le hn
  have h1 : 1 ≤ 6 ^ A := Nat.one_le_pow A 6 (by norm_num)
  calc n ≤ R := hle
    _ = 1 * R := (one_mul R).symm
    _ ≤ 6 ^ A * R := Nat.mul_le_mul_right R h1

/-- Every member of `sgFamTwo` is at most `6 ^ A * R`. -/
theorem famTwo_le_of_mem {A R n : ℕ} (hn : n ∈ sgFamTwo A R) : n ≤ 6 ^ A * R := by
  simp only [sgFamTwo, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨a, m⟩, ⟨ha, hm⟩, rfl⟩ := hn
  have haA : a ≤ A := by
    have hlt := (Finset.mem_Ico.mp ha).2
    omega
  have hmle : m ≤ R / 2 := sgCop6Upto_le hm
  have hmR : m ≤ R := le_trans hmle (Nat.div_le_self R 2)
  have h2a : 2 ^ a ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) haA
  have h2A6 : 2 ^ A ≤ 6 ^ A := Nat.pow_le_pow_left (by norm_num) A
  calc 2 ^ a * m ≤ 2 ^ A * R := Nat.mul_le_mul h2a hmR
    _ ≤ 6 ^ A * R := Nat.mul_le_mul_right R h2A6

/-- Every member of `sgFamThree` is at most `6 ^ A * R`. -/
theorem famThree_le_of_mem {A R n : ℕ} (hn : n ∈ sgFamThree A R) : n ≤ 6 ^ A * R := by
  simp only [sgFamThree, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨b, m⟩, ⟨hb, hm⟩, rfl⟩ := hn
  have hbA : b ≤ A := by
    have hlt := (Finset.mem_Ico.mp hb).2
    omega
  have hmle : m ≤ R / 3 := sgCop6Upto_le hm
  have hmR : m ≤ R := le_trans hmle (Nat.div_le_self R 3)
  have h3b : 3 ^ b ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) hbA
  have h3A6 : 3 ^ A ≤ 6 ^ A := Nat.pow_le_pow_left (by norm_num) A
  calc 3 ^ b * m ≤ 3 ^ A * R := Nat.mul_le_mul h3b hmR
    _ ≤ 6 ^ A * R := Nat.mul_le_mul_right R h3A6

/-- Every member of `sgFamFour` is at most `6 ^ A * R`. -/
theorem famFour_le_of_mem {A R n : ℕ} (hn : n ∈ sgFamFour A R) : n ≤ 6 ^ A * R := by
  simp only [sgFamFour, Finset.mem_image, Finset.mem_product] at hn
  obtain ⟨⟨⟨a, b⟩, m⟩, ⟨⟨ha, hb⟩, hm⟩, rfl⟩ := hn
  show 2 ^ a * 3 ^ b * m ≤ 6 ^ A * R
  have haA : a ≤ A := Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2
  have hbA : b ≤ A := Nat.le_of_lt_succ (Finset.mem_Ico.mp hb).2
  have hmle : m ≤ R / 6 := sgCop6Upto_le hm
  have hmR : m ≤ R := le_trans hmle (Nat.div_le_self R 6)
  have h2a : 2 ^ a ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) haA
  have h3b : 3 ^ b ≤ 3 ^ A := Nat.pow_le_pow_right (by norm_num) hbA
  have h23 : 2 ^ a * 3 ^ b ≤ 2 ^ A * 3 ^ A := Nat.mul_le_mul h2a h3b
  have h23R : 2 ^ a * 3 ^ b * m ≤ 2 ^ A * 3 ^ A * R :=
    Nat.mul_le_mul h23 hmR
  have heq : 6 ^ A * R = 2 ^ A * 3 ^ A * R := by
    rw [← Nat.mul_pow 2 3 A]
  rw [heq]
  exact h23R

/-! ### The exact sum over the whole family -/

/-- The subfamilies `1, 2` union is disjoint from `sgFamThree`. -/
theorem disjoint_fam12_famThree (A R : ℕ) :
    Disjoint (sgFamOne R ∪ sgFamTwo A R) (sgFamThree A R) := by
  rw [Finset.disjoint_union_left]
  exact ⟨disjoint_famOne_famThree A R, disjoint_famTwo_famThree A R⟩

/-- The subfamilies `1, 2, 3` union is disjoint from `sgFamFour`. -/
theorem disjoint_fam123_famFour (A R : ℕ) :
    Disjoint (sgFamOne R ∪ sgFamTwo A R ∪ sgFamThree A R) (sgFamFour A R) := by
  rw [Finset.disjoint_union_left]
  refine ⟨?_, disjoint_famThree_famFour A R⟩
  rw [Finset.disjoint_union_left]
  exact ⟨disjoint_famOne_famFour A R, disjoint_famTwo_famFour A R⟩

/-- The exact finite value of the sum over the stripped family, grouped by
whether `a` and `b` are zero: the four subfamilies contribute `C(R)`,
`g₂·C(R/2)`, `g₃·C(R/3)` and `g₂·g₃·C(R/6)` where `g₂, g₃` are the truncated
geometric sums. -/
theorem sum_sgH_family (A R : ℕ) :
    ∑ n ∈ sgFamily A R, sgH n =
      sgHCop6Sum R
        + (∑ a ∈ Finset.Ico 1 (A + 1), (1 / 2 : ℝ) ^ a) * sgHCop6Sum (R / 2)
        + (∑ b ∈ Finset.Ico 1 (A + 1), (2 / 3 : ℝ) ^ b) * sgHCop6Sum (R / 3)
        + (∑ a ∈ Finset.Ico 1 (A + 1), (1 / 2 : ℝ) ^ a) *
          (∑ b ∈ Finset.Ico 1 (A + 1), (2 / 3 : ℝ) ^ b) * sgHCop6Sum (R / 6) := by
  unfold sgFamily
  rw [Finset.sum_union (disjoint_fam123_famFour A R),
    Finset.sum_union (disjoint_fam12_famThree A R),
    Finset.sum_union (disjoint_famOne_famTwo A R)]
  rw [sum_sgH_famOne, sum_sgH_famTwo, sum_sgH_famThree, sum_sgH_famFour]

/-! ### The per-cutoff bound -/

/-- The per-cutoff family bound: for every exponent cutoff `A`, the truncated
Selberg denominator dominates the family sum with the truncated geometric
coefficients `1 - 2^{-A}` and `2(1 - (2/3)^A)`.  The full coefficients
`1, 1, 2, 2` are the limit `A → ∞`. -/
theorem sum_sgH_family_le_truncatedSelbergDenominator
    (x z R A : ℕ) (hz : R ≤ z) :
    sgHCop6Sum R + (1 - (1 / 2 : ℝ) ^ A) * sgHCop6Sum (R / 2)
      + 2 * (1 - (2 / 3 : ℝ) ^ A) * sgHCop6Sum (R / 3)
      + (1 - (1 / 2 : ℝ) ^ A) * (2 * (1 - (2 / 3 : ℝ) ^ A)) * sgHCop6Sum (R / 6) ≤
    truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  have hpos : ∀ n ∈ sgFamily A R, 0 < n := by
    intro n hn
    simp only [sgFamily, Finset.mem_union] at hn
    rcases hn with ((h1 | h2) | h3) | h4
    · exact sgCop6Upto_pos h1
    · exact pos_of_mem_famTwo h2
    · exact pos_of_mem_famThree h3
    · exact pos_of_mem_famFour h4
  have hrad : ∀ n ∈ sgFamily A R, sgRad n ≤ R := by
    intro n hn
    simp only [sgFamily, Finset.mem_union] at hn
    rcases hn with ((h1 | h2) | h3) | h4
    · exact sgRad_le_of_mem_famOne h1
    · exact sgRad_le_of_mem_famTwo h2
    · exact sgRad_le_of_mem_famThree h3
    · exact sgRad_le_of_mem_famFour h4
  have hM : ∀ n ∈ sgFamily A R, n ≤ 6 ^ A * R := by
    intro n hn
    simp only [sgFamily, Finset.mem_union] at hn
    rcases hn with ((h1 | h2) | h3) | h4
    · exact famOne_le_of_mem h1
    · exact famTwo_le_of_mem h2
    · exact famThree_le_of_mem h3
    · exact famFour_le_of_mem h4
  have hfin := sum_sgH_finset_le_truncatedSelbergDenominator x z R (6 ^ A * R) hz
    (sgFamily A R) hpos hrad hM
  rw [sum_sgH_family A R, geom_half_sum A, geom_twothirds_sum A] at hfin
  exact hfin


/-! ### The limit passage: full coefficients -/

/-- The full-coefficient family bound: the denominator dominates
`C(2^k) + C(2^k/2) + 2·C(2^k/3) + 2·C(2^k/6)` exactly.  The passage is the
limit `A → ∞` of the per-cutoff bounds
`sum_sgH_family_le_truncatedSelbergDenominator` (route (a) of the brief):
the truncated coefficients `1 - 2^{-A}` and `2(1 - (2/3)^A)` tend to `1` and
`2` while the denominator, being independent of `A`, stays fixed. -/
theorem truncatedSelbergDenominator_ge_family (x z k : ℕ) (hz : 2 ^ k ≤ z) :
    sgHCop6Sum (2 ^ k) + sgHCop6Sum (2 ^ k / 2) + 2 * sgHCop6Sum (2 ^ k / 3)
      + 2 * sgHCop6Sum (2 ^ k / 6) ≤
    truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) := by
  have key : ∀ A : ℕ,
      sgHCop6Sum (2 ^ k) + (1 - (1 / 2 : ℝ) ^ A) * sgHCop6Sum (2 ^ k / 2)
        + 2 * (1 - (2 / 3 : ℝ) ^ A) * sgHCop6Sum (2 ^ k / 3)
        + (1 - (1 / 2 : ℝ) ^ A) * (2 * (1 - (2 / 3 : ℝ) ^ A)) *
          sgHCop6Sum (2 ^ k / 6) ≤
        truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) := by
    intro A
    exact sum_sgH_family_le_truncatedSelbergDenominator x z (2 ^ k) A hz
  have hp1 : Tendsto (fun A : ℕ => (1 / 2 : ℝ) ^ A) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp2 : Tendsto (fun A : ℕ => (2 / 3 : ℝ) ^ A) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs1 : Tendsto (fun A : ℕ => 1 - (1 / 2 : ℝ) ^ A) Filter.atTop
      (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hp1
  have hs2 : Tendsto (fun A : ℕ => 1 - (2 / 3 : ℝ) ^ A) Filter.atTop
      (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hp2
  have hs2' : Tendsto (fun A : ℕ => 2 * (1 - (2 / 3 : ℝ) ^ A)) Filter.atTop
      (nhds (2 * (1 - 0))) := hs2.const_mul 2
  have hmul : Tendsto (fun A : ℕ => (1 - (1 / 2 : ℝ) ^ A) * (2 * (1 - (2 / 3 : ℝ) ^ A)))
      Filter.atTop (nhds ((1 - 0) * (2 * (1 - 0)))) := hs1.mul hs2'
  have ht2 : Tendsto (fun A : ℕ => (1 - (1 / 2 : ℝ) ^ A) * sgHCop6Sum (2 ^ k / 2))
      Filter.atTop (nhds ((1 - 0) * sgHCop6Sum (2 ^ k / 2))) :=
    hs1.mul tendsto_const_nhds
  have ht3 : Tendsto (fun A : ℕ => 2 * (1 - (2 / 3 : ℝ) ^ A) * sgHCop6Sum (2 ^ k / 3))
      Filter.atTop (nhds (2 * (1 - 0) * sgHCop6Sum (2 ^ k / 3))) :=
    hs2'.mul tendsto_const_nhds
  have ht4 : Tendsto (fun A : ℕ => (1 - (1 / 2 : ℝ) ^ A) * (2 * (1 - (2 / 3 : ℝ) ^ A)) *
      sgHCop6Sum (2 ^ k / 6)) Filter.atTop
      (nhds ((1 - 0) * (2 * (1 - 0)) * sgHCop6Sum (2 ^ k / 6))) :=
    hmul.mul tendsto_const_nhds
  have step1 := (tendsto_const_nhds (x := sgHCop6Sum (2 ^ k))).add ht2
  have step2 := step1.add ht3
  have step3 := step2.add ht4
  have hle := le_of_tendsto step3 (Eventually.of_forall key)
  have heq : sgHCop6Sum (2 ^ k) + (1 - 0) * sgHCop6Sum (2 ^ k / 2)
      + 2 * (1 - 0) * sgHCop6Sum (2 ^ k / 3)
      + (1 - 0) * (2 * (1 - 0)) * sgHCop6Sum (2 ^ k / 6) =
      sgHCop6Sum (2 ^ k) + sgHCop6Sum (2 ^ k / 2) + 2 * sgHCop6Sum (2 ^ k / 3)
      + 2 * sgHCop6Sum (2 ^ k / 6) := by ring
  rw [heq] at hle
  exact hle

end

end PsiQ2
