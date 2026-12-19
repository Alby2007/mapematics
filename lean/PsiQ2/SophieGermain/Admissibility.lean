import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Local admissibility for the Sophie Germain congruence pair

This file records the elementary local facts used by the Sophie Germain sieve:
the excluded residue classes for `n(2n+1)`, their exact cardinalities for prime
moduli, and the positivity of the odd-prime singular product.  These results are
unconditional.

The numerical value of the product is intentionally not asserted here; only its
positivity is needed for the sieve and is therefore the theorem formalised.
-/

open Finset

namespace PsiQ2

def sgBadResidues (r : ℕ) [NeZero r] : Finset (ZMod r) :=
  Finset.univ.filter fun n => n * (2 * n + 1) = 0

theorem sgBadResidues_mem_iff {r : ℕ} [NeZero r] (x : ZMod r) :
    x ∈ sgBadResidues r ↔ x * (2 * x + 1) = 0 := by
  simp [sgBadResidues]

theorem sgBadResidues_two_eq_zero_singleton :
    sgBadResidues 2 = {0} := by
  decide

theorem sgBadResidues_eq_pair_of_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    sgBadResidues r = {0, -(2 : ZMod r)⁻¹} := by
  have hr : r.Prime := Fact.out
  ext x
  rw [sgBadResidues_mem_iff]
  constructor
  · intro hx
    have hxor := mul_eq_zero.mp hx
    rcases hxor with hx0 | hxlin
    · simp [hx0]
    · have h2ne : (2 : ZMod r) ≠ 0 := by
        change ((2 : ℕ) : ZMod r) ≠ 0
        intro hz
        have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
      have h2x : 2 * x = -1 := by
        exact eq_neg_of_add_eq_zero_left hxlin
      have hxroot : x = -(2 : ZMod r)⁻¹ := by
        calc
          x = (2 : ZMod r)⁻¹ * (2 * x) := by
            rw [inv_mul_cancel_left₀ h2ne x]
          _ = (2 : ZMod r)⁻¹ * (-1) := by rw [h2x]
          _ = -(2 : ZMod r)⁻¹ := by ring
      simp [hxroot]
  · intro hx
    simp at hx
    rcases hx with rfl | rfl
    · simp
    · have h2ne : (2 : ZMod r) ≠ 0 := by
        change ((2 : ℕ) : ZMod r) ≠ 0
        intro hz
        have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
      have hfac : 2 * (-(2 : ZMod r)⁻¹) + 1 = 0 := by
        calc
          2 * (-(2 : ZMod r)⁻¹) + 1 = -(2 * (2 : ZMod r)⁻¹) + 1 := by ring
          _ = -1 + 1 := by rw [mul_inv_cancel₀ h2ne]
          _ = 0 := by ring
      rw [hfac, mul_zero]

theorem card_sgBadResidues_two : (sgBadResidues 2).card = 1 := by
  rw [sgBadResidues_two_eq_zero_singleton]
  simp

theorem card_sgBadResidues_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    (sgBadResidues r).card = 2 := by
  have hr : r.Prime := Fact.out
  rw [sgBadResidues_eq_pair_of_odd_prime hr2]
  apply Finset.card_pair
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro hz
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  intro hzero
  have hinvzero : (2 : ZMod r)⁻¹ = 0 := by
    exact neg_eq_zero.mp hzero.symm
  exact inv_ne_zero h2ne hinvzero

/-- Exactly two reduced residue classes modulo an odd prime make `n(2n+1)`
vanish.  The second root is the modular inverse expression `-2⁻¹`, represented
here by some natural number below `r`. -/
theorem sgBadResidueClasses_eq_pair_of_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    ∃ m : ℕ, 0 < m ∧ m < r ∧
      ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ n * (2 * n + 1)) = {0, m} := by
  have hr : r.Prime := Fact.out
  have hrpos : 0 < r := hr.pos
  have hodd : Odd r := hr.odd_of_ne_two hr2
  obtain ⟨m, hmr⟩ := hodd
  have hm_lt : m < r := by omega
  have hm_pos : 0 < m := by
    have hrge : 2 ≤ r := hr.two_le
    omega
  refine ⟨m, hm_pos, hm_lt, ?_⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro hz
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  have hmroot : (m : ZMod r) = -(2 : ZMod r)⁻¹ := by
    have hnat : ((2 * m + 1 : ℕ) : ZMod r) = 0 := by
      rw [← hmr]
      exact ZMod.natCast_self r
    push_cast at hnat
    have hlin : 2 * (m : ZMod r) = -1 := eq_neg_of_add_eq_zero_left hnat
    calc
      (m : ZMod r) = (2 : ZMod r)⁻¹ * (2 * (m : ZMod r)) := by
        rw [inv_mul_cancel_left₀ h2ne]
      _ = (2 : ZMod r)⁻¹ * (-1) := by rw [hlin]
      _ = -(2 : ZMod r)⁻¹ := by ring
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    rcases hx with ⟨⟨_hx0, hxr⟩, hdvd⟩
    have hxlt : x < r := by omega
    have hxcastzero : (x : ZMod r) * (2 * (x : ZMod r) + 1) = 0 := by
      have hcast : ((x * (2 * x + 1) : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hcast
      exact hcast
    have hmem : (x : ZMod r) ∈ sgBadResidues r := by
      rw [sgBadResidues_mem_iff]
      exact hxcastzero
    rw [sgBadResidues_eq_pair_of_odd_prime hr2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hzero | hroot
    · left
      have hv := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt hxlt] at hv
      simpa using hv
    · right
      have hxmcast : (x : ZMod r) = (m : ZMod r) := hroot.trans hmroot.symm
      have hv := congrArg ZMod.val hxmcast
      rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hm_lt] at hv
      exact hv
  · intro hx
    rcases hx with rfl | hxeq
    · constructor
      · exact ⟨Nat.zero_le 0, by omega⟩
      · simp
    · rw [hxeq]
      constructor
      · exact ⟨Nat.zero_le m, Nat.le_sub_one_of_lt hm_lt⟩
      · have hmcastmem : (-(2 : ZMod r)⁻¹) ∈ sgBadResidues r := by
          rw [sgBadResidues_eq_pair_of_odd_prime hr2]
          simp
        rw [sgBadResidues_mem_iff] at hmcastmem
        have hmcastzero : (m : ZMod r) * (2 * (m : ZMod r) + 1) = 0 := by
          rwa [hmroot]
        have hcast : ((m * (2 * m + 1) : ℕ) : ZMod r) = 0 := by
          push_cast
          exact hmcastzero
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

theorem card_sgBadResidueClasses_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ n * (2 * n + 1)).card = 2 := by
  obtain ⟨m, hm_pos, _hm_lt, hset⟩ := sgBadResidueClasses_eq_pair_of_odd_prime (r := r) hr2
  rw [hset]
  exact Finset.card_pair (by omega)

theorem card_sgBadResidueClasses_two :
    ((Finset.Icc 0 (2 - 1)).filter fun n => 2 ∣ n * (2 * n + 1)).card = 1 := by
  decide

/-- For every prime modulus, at least one reduced residue class is admissible
for the simultaneous condition `r ∤ n(2n+1)`. -/
theorem exists_admissible_residue_mod_prime {r : ℕ} [Fact r.Prime] :
    ∃ n : ℕ, n < r ∧ ¬ r ∣ n * (2 * n + 1) := by
  have hr : r.Prime := Fact.out
  have hrpos : 0 < r := hr.pos
  let s : Finset ℕ := (Finset.Icc 0 (r - 1)).filter fun n => r ∣ n * (2 * n + 1)
  have hcardlt : s.card < (Finset.Icc 0 (r - 1)).card := by
    have hcardall : (Finset.Icc 0 (r - 1)).card = r := by
      rw [Nat.card_Icc]
      omega
    rw [hcardall]
    rcases hr.eq_two_or_odd' with rfl | hodd
    · have htwo := card_sgBadResidueClasses_two
      unfold s
      rw [htwo]
      norm_num
    · have hr2 : r ≠ 2 := by
        intro hreq
        subst r
        obtain ⟨k, hk⟩ := hodd
        omega
      have hcard := card_sgBadResidueClasses_odd_prime (r := r) hr2
      unfold s
      rw [hcard]
      have hrge : 2 ≤ r := hr.two_le
      omega
  obtain ⟨n, hnall, hnnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardlt
  have hn_bounds := Finset.mem_Icc.mp hnall
  refine ⟨n, by omega, ?_⟩
  intro hdvd
  apply hnnot
  exact Finset.mem_filter.mpr ⟨hnall, hdvd⟩

/-- The exact density of residue classes modulo `r` excluded by the condition
`r ∣ n(2n+1)`.  For prime moduli the cardinal theorems below evaluate it. -/
noncomputable def sgLocalDensity (r : ℕ) : ℝ :=
  ((((Finset.Icc 0 (r - 1)).filter fun n => r ∣ n * (2 * n + 1)).card : ℕ) : ℝ) / r

theorem sgLocalDensity_two : sgLocalDensity 2 = 1 / 2 := by
  unfold sgLocalDensity
  rw [card_sgBadResidueClasses_two]
  norm_num

theorem sgLocalDensity_of_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    sgLocalDensity r = 2 / (r : ℝ) := by
  unfold sgLocalDensity
  rw [card_sgBadResidueClasses_odd_prime hr2]
  norm_num

lemma inv_sq_pred_le_four_inv_sq {n : ℝ} (hn : 3 ≤ n) :
    1 / (n - 1) ^ 2 ≤ 4 / n ^ 2 := by
  have hnpos : 0 < n := by linarith
  have hhalfpos : 0 < n / 2 := by positivity
  have hle : n / 2 ≤ n - 1 := by linarith
  have hsq : (n / 2) ^ 2 ≤ (n - 1) ^ 2 :=
    pow_le_pow_left₀ hhalfpos.le hle 2
  calc
    1 / (n - 1) ^ 2 ≤ 1 / (n / 2) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hhalfpos 2) hsq
    _ = 4 / n ^ 2 := by
      field_simp
      ring

lemma inv_sq_pred_le_four_rpow {n : ℝ} (hn : 3 ≤ n) :
    1 / (n - 1) ^ 2 ≤ 4 * n ^ (-2 : ℝ) := by
  have hnpos : 0 < n := by linarith
  calc
    1 / (n - 1) ^ 2 ≤ 4 / n ^ 2 := inv_sq_pred_le_four_inv_sq hn
    _ = 4 * n ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hnpos.le]
      field_simp
      rw [Real.rpow_two]

abbrev OddPrimes := {p : Nat.Primes // (p : ℕ) ≠ 2}

noncomputable def sgLocalError (p : OddPrimes) : ℝ :=
  1 / (((p : ℕ) : ℝ) - 1) ^ 2

theorem oddprime_three_le (p : OddPrimes) : 3 ≤ (p : ℕ) := by
  have hp2 : 2 ≤ (p : ℕ) := p.1.2.two_le
  have hne : (p : ℕ) ≠ 2 := p.2
  omega


theorem sgLocalError_nonneg (p : OddPrimes) : 0 ≤ sgLocalError p := by
  unfold sgLocalError
  have hn3nat : 3 ≤ (p : ℕ) := oddprime_three_le p
  have hn3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hn3nat
  have hbase : 0 ≤ ((p : ℕ) : ℝ) - 1 := by linarith
  exact div_nonneg zero_le_one (pow_nonneg hbase 2)

theorem sgLocalError_summable :
    Summable fun p : OddPrimes => sgLocalError p := by
  have hbase0 : Summable fun p : Nat.Primes => (((p : ℕ) : ℝ)) ^ (-2 : ℝ) :=
    Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
  have hbase : Summable fun p : OddPrimes => (((p : ℕ) : ℝ)) ^ (-2 : ℝ) :=
    hbase0.subtype (fun p : Nat.Primes => (p : ℕ) ≠ 2)
  refine Summable.of_nonneg_of_le (fun p => sgLocalError_nonneg p) (fun p => ?_) (hbase.mul_left 4)
  unfold sgLocalError
  exact inv_sq_pred_le_four_rpow (by exact_mod_cast oddprime_three_le p)

theorem sgLocalError_lt_one (p : OddPrimes) : sgLocalError p < 1 := by
  unfold sgLocalError
  let n : ℝ := (p : ℕ)
  have hn3raw : (3 : ℝ) ≤ (p : ℕ) := by
    have hn3nat : 3 ≤ (p : ℕ) := oddprime_three_le p
    exact_mod_cast hn3nat
  have hn3 : (3 : ℝ) ≤ n := hn3raw
  have hbase : (2 : ℝ) ≤ n - 1 := by linarith
  have hbasepos : 0 < n - 1 := by linarith
  have hsq : (2 : ℝ) ^ 2 ≤ (n - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  have hle : 1 / (n - 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (by positivity : (0:ℝ) < 2) 2) hsq
  have hlequarter : 1 / (n - 1) ^ 2 ≤ 1 / 4 := by
    calc
      1 / (n - 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 2 := hle
      _ = 1 / 4 := by norm_num
  change 1 / (n - 1) ^ 2 < 1
  linarith

noncomputable def sgSingularProduct : ℝ :=
  ∏' (p : OddPrimes), (1 - sgLocalError p)

theorem sgSingularProduct_multipliable :
    Multipliable fun p : OddPrimes => (1 - sgLocalError p) := by
  exact multipliable_one_sub_of_summable sgLocalError_summable.norm

theorem sgSingularProduct_pos : 0 < sgSingularProduct := by
  have hfacpos : ∀ p : OddPrimes, 0 < (1 - sgLocalError p) := fun p =>
    sub_pos.mpr (sgLocalError_lt_one p)
  have hnonneg0 : 0 ≤ ∏' (p : OddPrimes), (1 - sgLocalError p) :=
    tprod_nonneg (fun p => (hfacpos p).le)
  have hnonneg : 0 ≤ sgSingularProduct := by
    simpa [sgSingularProduct] using hnonneg0
  have hnorm : Summable fun p : OddPrimes => ‖sgLocalError p‖ :=
    sgLocalError_summable.norm
  have hnegsum : Summable fun p : OddPrimes => ‖-sgLocalError p‖ := by
    simpa [norm_neg] using hnorm
  have hneform :
      (∏' (p : OddPrimes), ((1 : ℝ) + -sgLocalError p)) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable ?_ hnegsum
    intro p
    exact ne_of_gt (hfacpos p)
  have hne : sgSingularProduct ≠ 0 := by
    simpa [sgSingularProduct, sub_eq_add_neg] using hneform
  exact lt_of_le_of_ne hnonneg hne.symm

end PsiQ2
