import PsiQ2.SophieGermain.OptimalBound
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Tactic

/-!
# Sharpened divisor-error estimates for the Selberg sieve

This file sharpens the two elementary inputs in the Sophie Germain error sum.
The exact lcm-pair count `Nat.card_pair_lcm_eq` gives the standard
`3^ω(d)` bound for squared Selberg coefficients at squarefree moduli.  Ordered
factorization tuples then give a polylogarithmic summatory bound for
`6^ω(d)` over squarefree integers.
-/

noncomputable section
namespace PsiQ2

open Finset
open scoped ArithmeticFunction.omega

/-- The ordered factorization tuple count `τ₆(n)`. -/
def tauSix (n : ℕ) : ℕ := (Nat.finMulAntidiag 6 n).card

theorem tauSix_eq_six_pow_primeFactors_card_of_squarefree {n : ℕ}
    (hn : Squarefree n) :
    tauSix n = 6 ^ n.primeFactors.card := by
  rw [tauSix, Nat.card_finMulAntidiag_of_squarefree hn,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- The squared Selberg coefficients have the standard ternary divisor bound
at squarefree moduli: independently of the weights, each prime can occur in the
first divisor, the second divisor, or both. -/
theorem abs_lambdaSquared_le_three_pow_primeFactors_card_of_squarefree
    (w : ℕ → ℝ) (hw : ∀ d, |w d| ≤ 1) {d : ℕ} (hsq : Squarefree d) :
    |(BoundingSieve.lambdaSquared w) d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  classical
  unfold BoundingSieve.lambdaSquared
  let P : Finset (ℕ × ℕ) :=
    (d.divisors ×ˢ d.divisors).filter fun p => p.1.lcm p.2 = d
  have hrewrite :
      (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        if d = Nat.lcm d1 d2 then w d1 * w d2 else 0) =
      ∑ p ∈ P, w p.1 * w p.2 := by
    dsimp [P]
    rw [Finset.sum_filter, Finset.sum_product]
    simp [eq_comm]
  rw [hrewrite]
  calc
    |∑ p ∈ P, w p.1 * w p.2| ≤ ∑ p ∈ P, |w p.1 * w p.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [abs_mul]
      simpa using mul_le_mul (hw p.1) (hw p.2) (abs_nonneg _) zero_le_one
    _ = (P.card : ℝ) := by simp
    _ = (3 : ℝ) ^ d.primeFactors.card := by
      have hcard : P.card = 3 ^ ω d := by
        dsimp [P]
        exact Nat.card_pair_lcm_eq hsq
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hcard
      exact_mod_cast hcard

/-- The Sophie Germain error sum is bounded by the finite weighted divisor sum
with local factor `6^ω(d)`. -/
theorem sgBoundingSieve_errSum_truncatedOptimal_le_six_pow_sum
    (x z R : ℕ) (hR : 1 ≤ R) :
    (sgBoundingSieve x z).errSum
        (BoundingSieve.lambdaSquared
          (truncatedSelbergOptimalLambda (sgBoundingSieve x z) R)) ≤
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (6 : ℝ) ^ d.primeFactors.card := by
  classical
  let S : BoundingSieve := sgBoundingSieve x z
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hwabs : ∀ d, |w d| ≤ 1 := fun d =>
    abs_truncatedSelbergOptimalLambda_le_one S hR (d := d)
  have hstart := sgBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card x z w
  change S.errSum (BoundingSieve.lambdaSquared w) ≤
    ∑ d ∈ (primorial z).divisors,
      |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card at hstart
  have hsupp : ∀ e, R < e → w e = 0 := fun e he =>
    truncatedSelbergOptimalLambda_eq_zero_of_lt (S := S) he
  have hfiltereq :
      (∑ d ∈ (primorial z).divisors,
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card) =
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := by
    symm
    apply Finset.sum_subset
    · intro d hd
      exact (Finset.mem_filter.mp hd).1
    · intro d hdP hdnot
      have hdle : ¬ d ≤ R ^ 2 := by
        intro hle
        exact hdnot (Finset.mem_filter.mpr ⟨hdP, hle⟩)
      have hdgt : R ^ 2 < d := not_le.mp hdle
      have hzero : (BoundingSieve.lambdaSquared w) d = 0 :=
        lambdaSquared_eq_zero_of_sq_lt w R d hsupp hdgt
      simp [hzero]
  rw [hfiltereq] at hstart
  refine hstart.trans ?_
  refine Finset.sum_le_sum fun d hd => ?_
  have hdP : d ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hsqd : Squarefree d :=
    Squarefree.squarefree_of_dvd hdP (squarefree_primorial z)
  have hcoeff := abs_lambdaSquared_le_three_pow_primeFactors_card_of_squarefree
    w hwabs hsqd
  have hnonneg : 0 ≤ (2 : ℝ) ^ d.primeFactors.card := by positivity
  calc
    |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card ≤
        ((3 : ℝ) ^ d.primeFactors.card) * (2 : ℝ) ^ d.primeFactors.card :=
      mul_le_mul_of_nonneg_right hcoeff hnonneg
    _ = (6 : ℝ) ^ d.primeFactors.card := by
      rw [← mul_pow]
      norm_num


/-- Positive ordered `k`-factor tuples whose product is at most `y`.  This is
the finite unpacking used to estimate ordered divisor sums. -/
def positiveMulTupleLE (k y : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 y).filter
    fun f => (∏ i, f i) ≤ y

theorem mem_positiveMulTupleLE {k y : ℕ} {f : Fin k → ℕ} :
    f ∈ positiveMulTupleLE k y ↔
      (∀ i, 1 ≤ f i ∧ f i ≤ y) ∧ (∏ i, f i) ≤ y := by
  classical
  simp [positiveMulTupleLE]

theorem prod_pos_of_mem_positiveMulTupleLE {k y : ℕ} {f : Fin k → ℕ}
    (hf : f ∈ positiveMulTupleLE k y) : 0 < ∏ i, f i := by
  have hcoord := (mem_positiveMulTupleLE.mp hf).1
  exact Finset.prod_pos fun i _ => hcoord i |>.1

theorem prod_mem_Icc_of_mem_positiveMulTupleLE {k y : ℕ} {f : Fin k → ℕ}
    (hf : f ∈ positiveMulTupleLE k y) :
    ∏ i, f i ∈ Finset.Icc 1 y := by
  exact Finset.mem_Icc.mpr
    ⟨prod_pos_of_mem_positiveMulTupleLE hf,
      (mem_positiveMulTupleLE.mp hf).2⟩

theorem coord_le_prod_of_mem_positiveMulTupleLE {k y : ℕ} {f : Fin k → ℕ}
    (hf : f ∈ positiveMulTupleLE k y) (i : Fin k) :
    f i ≤ ∏ j, f j := by
  have hcoord := (mem_positiveMulTupleLE.mp hf).1
  have hposprod : 0 < ∏ j, f j := prod_pos_of_mem_positiveMulTupleLE hf
  exact Nat.le_of_dvd hposprod (Finset.dvd_prod_of_mem f (Finset.mem_univ i))


/-- The ordered factorization count with exactly `k` positive factors. -/
def orderedFactorizationCount (k n : ℕ) : ℕ :=
  (Nat.finMulAntidiag k n).card

theorem tauSix_eq_orderedFactorizationCount_six (n : ℕ) :
    tauSix n = orderedFactorizationCount 6 n := rfl

/-- Fibers of the product map on positive bounded tuples are exactly
`Nat.finMulAntidiag`. -/
theorem filter_positiveMulTupleLE_prod_eq_finMulAntidiag
    {k y n : ℕ} (hn : n ∈ Finset.Icc 1 y) :
    (positiveMulTupleLE k y).filter (fun f => (∏ i, f i) = n) =
      Nat.finMulAntidiag k n := by
  classical
  ext f
  constructor
  · intro hf
    have hf' := Finset.mem_filter.mp hf
    have hprod : (∏ i, f i) = n := hf'.2
    have hnpos : n ≠ 0 := by
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      omega
    exact Nat.mem_finMulAntidiag.mpr ⟨hprod, hnpos⟩
  · intro hf
    have hfanti := Nat.mem_finMulAntidiag.mp hf
    rcases hfanti with ⟨hprod, hn0⟩
    refine Finset.mem_filter.mpr ⟨?_, hprod⟩
    refine mem_positiveMulTupleLE.mpr ⟨?_, ?_⟩
    · intro i
      have hdvd : f i ∣ n := Nat.dvd_of_mem_finMulAntidiag hf i
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hle_n : f i ≤ n := Nat.le_of_dvd hnpos hdvd
      have hny : n ≤ y := (Finset.mem_Icc.mp hn).2
      have hne : f i ≠ 0 := Nat.ne_zero_of_mem_finMulAntidiag hf i
      exact ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne), hle_n.trans hny⟩
    · rw [hprod]
      exact (Finset.mem_Icc.mp hn).2

/-- The exact finite unpacking of the summatory ordered factorization count. -/
theorem sum_orderedFactorizationCount_eq_card_positiveMulTupleLE (k y : ℕ) :
    (∑ n ∈ Finset.Icc 1 y, orderedFactorizationCount k n) =
      (positiveMulTupleLE k y).card := by
  classical
  symm
  have hmap : ((positiveMulTupleLE k y : Finset (Fin k → ℕ)) : Set (Fin k → ℕ)).MapsTo
      (fun f => ∏ i, f i) (Finset.Icc 1 y : Finset ℕ) := by
    intro f hf
    exact prod_mem_Icc_of_mem_positiveMulTupleLE hf
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [filter_positiveMulTupleLE_prod_eq_finMulAntidiag hn]
  rfl


theorem card_positiveMulTupleLE_one_le (y : ℕ) :
    (positiveMulTupleLE 1 y).card ≤ y := by
  classical
  unfold positiveMulTupleLE
  calc
    ((Fintype.piFinset fun _ : Fin 1 => Finset.Icc 1 y).filter
        fun f => (∏ i, f i) ≤ y).card ≤
        (Fintype.piFinset fun _ : Fin 1 => Finset.Icc 1 y).card :=
      Finset.card_filter_le _ _
    _ = y := by simp

/-- Tuples of length `k+1` with prescribed first coordinate inject by deletion
of that coordinate into length-`k` tuples at the reduced product bound. -/
theorem card_positiveMulTupleLE_head_fiber_le
    (k y m : ℕ) (hm : 1 ≤ m) :
    ((positiveMulTupleLE (k + 1) y).filter fun f => f 0 = m).card ≤
      (positiveMulTupleLE k (y / m)).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun f => Fin.tail f) ?_ ?_
  · intro f hf
    have hf' := Finset.mem_filter.mp hf
    have hfT : f ∈ positiveMulTupleLE (k + 1) y := hf'.1
    have hf0 : f 0 = m := hf'.2
    have hmem := mem_positiveMulTupleLE.mp hfT
    have hprodT : (∏ i, f i) ≤ y := hmem.2
    have htailpos : 0 < ∏ i : Fin k, f i.succ :=
      Finset.prod_pos fun i _ => (hmem.1 i.succ).1
    have hmulprod : m * (∏ i : Fin k, f i.succ) ≤ y := by
      calc
        m * (∏ i : Fin k, f i.succ) = f 0 * ∏ i : Fin k, f i.succ := by rw [hf0]
        _ = ∏ i, f i := (Fin.prod_univ_succ f).symm
        _ ≤ y := hprodT
    have htailprod : (∏ i : Fin k, f i.succ) ≤ y / m := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr ?_
      rwa [mul_comm]
    refine mem_positiveMulTupleLE.mpr ⟨?_, htailprod⟩
    intro i
    constructor
    · exact (hmem.1 i.succ).1
    · have hdvd : f i.succ ∣ ∏ j : Fin k, f j.succ :=
        Finset.dvd_prod_of_mem (fun j : Fin k => f j.succ) (Finset.mem_univ i)
      have hleprod : f i.succ ≤ ∏ j : Fin k, f j.succ :=
        Nat.le_of_dvd htailpos hdvd
      exact hleprod.trans htailprod
  · intro f hf g hg htail
    change Fin.tail f = Fin.tail g at htail
    have hf0 : f 0 = m := (Finset.mem_filter.mp hf).2
    have hg0 : g 0 = m := (Finset.mem_filter.mp hg).2
    calc
      f = Fin.cons (f 0) (Fin.tail f) := (Fin.cons_self_tail f).symm
      _ = Fin.cons (g 0) (Fin.tail g) := by rw [hf0, hg0, htail]
      _ = g := Fin.cons_self_tail g

/-- Recursive cardinality bound obtained by fixing the first factor. -/
theorem card_positiveMulTupleLE_succ_le_sum (k y : ℕ) :
    (positiveMulTupleLE (k + 1) y).card ≤
      ∑ m ∈ Finset.Icc 1 y, (positiveMulTupleLE k (y / m)).card := by
  classical
  let T : Finset (Fin (k + 1) → ℕ) := positiveMulTupleLE (k + 1) y
  have hmap : ((T : Finset (Fin (k + 1) → ℕ)) : Set (Fin (k + 1) → ℕ)).MapsTo
      (fun f => f 0) (Finset.Icc 1 y : Finset ℕ) := by
    intro f hf
    have hmem := mem_positiveMulTupleLE.mp hf
    exact Finset.mem_Icc.mpr (hmem.1 0)
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  dsimp [T] at hcard
  rw [hcard]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  exact card_positiveMulTupleLE_head_fiber_le k y m hm1


theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    simp at hx ⊢
    omega
  · intro x hx hxnot
    positivity

theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  unfold harmonic
  positivity

theorem harmonic_cast_real_eq_sum_inv_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_eq_sum_Icc (n := n))
  simpa using h

/-- The recursive positive-tuple cardinality estimate, in real logarithmic
units represented exactly by harmonic numbers. -/
theorem card_positiveMulTupleLE_le_mul_harmonic_pow
    (k y : ℕ) (hk : 1 ≤ k) (hy : 1 ≤ y) :
    ((positiveMulTupleLE k y).card : ℝ) ≤
      (y : ℝ) * (harmonic y : ℝ) ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
      have hcard := card_positiveMulTupleLE_one_le y
      have hcardreal : ((positiveMulTupleLE 1 y).card : ℝ) ≤ y := by
        exact_mod_cast hcard
      simpa using hcardreal
  | succ k hk ih =>
      have hrec := card_positiveMulTupleLE_succ_le_sum k y
      have hrecreal : ((positiveMulTupleLE (k + 1) y).card : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 y,
            ((positiveMulTupleLE k (y / m)).card : ℝ) := by
        exact_mod_cast hrec
      have hterm : ∀ m ∈ Finset.Icc 1 y,
          ((positiveMulTupleLE k (y / m)).card : ℝ) ≤
            ((y : ℝ) / m) * (harmonic y : ℝ) ^ (k - 1) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
        have hz1 : 1 ≤ y / m := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr ?_
          simpa using hmy
        have hih := ih (y / m) hz1
        have hzley : y / m ≤ y := Nat.div_le_self y m
        have hharmq : harmonic (y / m) ≤ harmonic y := harmonic_mono hzley
        have hharm : (harmonic (y / m) : ℝ) ≤ harmonic y := by
          exact_mod_cast hharmq
        have hHnonneg : (0 : ℝ) ≤ harmonic (y / m) := by
          exact_mod_cast harmonic_nonneg (y / m)
        have hpow : (harmonic (y / m) : ℝ) ^ (k - 1) ≤
            (harmonic y : ℝ) ^ (k - 1) :=
          pow_le_pow_left₀ hHnonneg hharm (k - 1)
        have hzreal : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := Nat.cast_div_le
        have hpownonneg : (0 : ℝ) ≤ (harmonic (y / m) : ℝ) ^ (k - 1) :=
          pow_nonneg hHnonneg _
        have hzdivnonneg : (0 : ℝ) ≤ (y : ℝ) / m := by positivity
        exact hih.trans (mul_le_mul hzreal hpow hpownonneg hzdivnonneg)
      have hsumle :
          (∑ m ∈ Finset.Icc 1 y,
            ((positiveMulTupleLE k (y / m)).card : ℝ)) ≤
            ∑ m ∈ Finset.Icc 1 y,
              ((y : ℝ) / m) * (harmonic y : ℝ) ^ (k - 1) :=
        Finset.sum_le_sum hterm
      have hfactor :
          (∑ m ∈ Finset.Icc 1 y,
              ((y : ℝ) / m) * (harmonic y : ℝ) ^ (k - 1)) =
            (y : ℝ) * (harmonic y : ℝ) ^ (k - 1) *
              ∑ m ∈ Finset.Icc 1 y, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmpos : (0 : ℝ) < m := by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          exact_mod_cast (lt_of_lt_of_le zero_lt_one hm1)
        field_simp [ne_of_gt hmpos]
      have hharmonic := harmonic_cast_real_eq_sum_inv_Icc y
      calc
        ((positiveMulTupleLE (k + 1) y).card : ℝ) ≤
            ∑ m ∈ Finset.Icc 1 y,
              ((positiveMulTupleLE k (y / m)).card : ℝ) := hrecreal
        _ ≤ ∑ m ∈ Finset.Icc 1 y,
              ((y : ℝ) / m) * (harmonic y : ℝ) ^ (k - 1) := hsumle
        _ = (y : ℝ) * (harmonic y : ℝ) ^ (k - 1) *
              ∑ m ∈ Finset.Icc 1 y, (m : ℝ)⁻¹ := hfactor
        _ = (y : ℝ) * (harmonic y : ℝ) ^ (k - 1) * harmonic y := by
          rw [← hharmonic]
        _ = (y : ℝ) * (harmonic y : ℝ) ^ k := by
          have hkdecomp : k = (k - 1) + 1 := by omega
          calc
            (y : ℝ) * (harmonic y : ℝ) ^ (k - 1) * harmonic y
                = (y : ℝ) * (harmonic y : ℝ) ^ ((k - 1) + 1) := by
                  rw [pow_succ]
                  ring
            _ = (y : ℝ) * (harmonic y : ℝ) ^ k := by rw [← hkdecomp]


/-- Logarithmic form of the ordered-tuple cardinality estimate. -/
theorem card_positiveMulTupleLE_le_mul_one_add_log_pow
    (k y : ℕ) (hk : 1 ≤ k) (hy : 1 ≤ y) :
    ((positiveMulTupleLE k y).card : ℝ) ≤
      (y : ℝ) * (Real.log y + 1) ^ (k - 1) := by
  have hbase := card_positiveMulTupleLE_le_mul_harmonic_pow k y hk hy
  have hharm := harmonic_le_one_add_log y
  have hHnonneg : (0 : ℝ) ≤ harmonic y := by
    exact_mod_cast harmonic_nonneg y
  have hpow : (harmonic y : ℝ) ^ (k - 1) ≤ (Real.log y + 1) ^ (k - 1) := by
    simpa [add_comm] using pow_le_pow_left₀ hHnonneg hharm (k - 1)
  have hynonneg : (0 : ℝ) ≤ y := by positivity
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow hynonneg)

/-- Summatory ordered factorization estimate specialized to six factors. -/
theorem sum_tauSix_le_mul_one_add_log_pow_five
    (y : ℕ) (hy : 1 ≤ y) :
    (∑ n ∈ Finset.Icc 1 y, (tauSix n : ℝ)) ≤
      (y : ℝ) * (Real.log y + 1) ^ 5 := by
  have hsumnat := sum_orderedFactorizationCount_eq_card_positiveMulTupleLE 6 y
  have hsumtau :
      (∑ n ∈ Finset.Icc 1 y, tauSix n) = (positiveMulTupleLE 6 y).card := by
    calc
      (∑ n ∈ Finset.Icc 1 y, tauSix n) =
          ∑ n ∈ Finset.Icc 1 y, orderedFactorizationCount 6 n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            exact tauSix_eq_orderedFactorizationCount_six n
      _ = (positiveMulTupleLE 6 y).card := hsumnat
  have hsumreal : (∑ n ∈ Finset.Icc 1 y, (tauSix n : ℝ)) =
      ((positiveMulTupleLE 6 y).card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hsumtau
    simpa using hcast
  rw [hsumreal]
  simpa using card_positiveMulTupleLE_le_mul_one_add_log_pow 6 y (by omega) hy

/-- The standard polylogarithmic bound for the weighted squarefree divisor sum
with local factor `6^ω(d)`. -/
theorem sum_squarefree_six_pow_primeFactors_card_le
    (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ (Finset.Icc 1 y).filter Squarefree,
        (6 : ℝ) ^ d.primeFactors.card) ≤
      (y : ℝ) * (Real.log y + 1) ^ 5 := by
  classical
  let SF : Finset ℕ := (Finset.Icc 1 y).filter Squarefree
  have hrewrite :
      (∑ d ∈ SF, (6 : ℝ) ^ d.primeFactors.card) =
        ∑ d ∈ SF, (tauSix d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hnat := tauSix_eq_six_pow_primeFactors_card_of_squarefree hsq
    exact_mod_cast hnat.symm
  rw [hrewrite]
  have hsub : SF ⊆ Finset.Icc 1 y := by
    intro d hd
    exact (Finset.mem_filter.mp hd).1
  have hnonneg : ∀ d ∈ Finset.Icc 1 y, d ∉ SF → (0 : ℝ) ≤ tauSix d := by
    intro d hd1 hd2
    positivity
  have hextend :
      (∑ d ∈ SF, (tauSix d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 y, (tauSix d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  exact hextend.trans (sum_tauSix_le_mul_one_add_log_pow_five y hy)

end PsiQ2
