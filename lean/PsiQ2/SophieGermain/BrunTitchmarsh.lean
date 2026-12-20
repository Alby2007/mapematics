import PsiQ2.SophieGermain.DenominatorBound
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A one-dimensional Selberg sieve for primes in an arithmetic progression

The definitions in this file are generic arithmetic-progression sieve objects.
They do not use the linked Sophie Germain linear forms.  The modulus `ℓ` is
eventually specialized to an odd prime, which is the case needed later for the
companion-factor interval bound.
-/

noncomputable section
namespace PsiQ2

open Finset
open ArithmeticFunction

/-- The product of the primes at most `z`, with the prime `ℓ` omitted. -/
def primorialExcept (z ℓ : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (z + 1)).filter (fun p => p.Prime ∧ p ≠ ℓ), p

theorem primorialExcept_squarefree (z ℓ : ℕ) : Squarefree (primorialExcept z ℓ) := by
  unfold primorialExcept
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    fun p hp ↦ ((Finset.mem_filter.mp hp).2.1).squarefree
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hqq : q.Prime := (Finset.mem_filter.mp hq).2.1
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes hpp hqq).mpr hpq

theorem primorialExcept_ne_zero (z ℓ : ℕ) : primorialExcept z ℓ ≠ 0 :=
  (primorialExcept_squarefree z ℓ).ne_zero

theorem prime_dvd_primorialExcept_iff {p z ℓ : ℕ} (hp : p.Prime) :
    p ∣ primorialExcept z ℓ ↔ p ≤ z ∧ p ≠ ℓ := by
  unfold primorialExcept
  constructor
  · intro hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨q, hqmem, hpq⟩
    have hqrange := (Finset.mem_filter.mp hqmem).1
    have hqdata := (Finset.mem_filter.mp hqmem).2
    have hqle : q ≤ z := by
      rw [Finset.mem_range] at hqrange
      omega
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqdata.1).mp hpq
    subst q
    exact ⟨hqle, hqdata.2⟩
  · rintro ⟨hpz, hpl⟩
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hp, hpl⟩⟩)

/-- The one-dimensional sieve density `ν(p)=1/p`. -/
noncomputable def apNu : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p => (1 : ℝ) / p

theorem apNu_mult : apNu.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem apNu_apply_prime {p : ℕ} (hp : p.Prime) : apNu p = (1 : ℝ) / p := by
  unfold apNu
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton]

theorem apNu_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < apNu p := by
  rw [apNu_apply_prime hp]
  exact div_pos zero_lt_one (by exact_mod_cast hp.pos)

theorem apNu_lt_one_of_prime {p : ℕ} (hp : p.Prime) : apNu p < 1 := by
  rw [apNu_apply_prime hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < p := by positivity
  rw [div_lt_iff₀ hppos]
  nlinarith

/-- The integers in one fixed progression modulo `ℓ`. -/
def primesAPSieveSupport (x ℓ a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ]

/-- The one-dimensional congruence sieve on a progression modulo `ℓ`, sifting
by the primes at most `z` other than `ℓ`. -/
noncomputable def primesAPBoundingSieve (x z ℓ a : ℕ) : BoundingSieve where
  support := primesAPSieveSupport x ℓ a
  prodPrimes := primorialExcept z ℓ
  prodPrimes_squarefree := primorialExcept_squarefree z ℓ
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (x : ℝ) / ℓ
  nu := apNu
  nu_mult := apNu_mult
  nu_pos_of_prime := fun p hp _ => apNu_pos_of_prime hp
  nu_lt_one_of_prime := fun p hp _ => apNu_lt_one_of_prime hp


theorem primesAPSieve_multSum_eq_card (x z ℓ a d : ℕ) :
    (primesAPBoundingSieve x z ℓ a).multSum d =
      ((((Finset.Icc 1 x).filter fun n =>
        n ≡ a [MOD ℓ] ∧ d ∣ n).card) : ℝ) := by
  classical
  simp [BoundingSieve.multSum, primesAPBoundingSieve, primesAPSieveSupport]
  rw [Finset.filter_filter]

/-- On divisors of the sifted product, the one-dimensional density is exactly
`1/d`. -/
theorem apNu_eq_inv_of_dvd_primorialExcept {d z ℓ : ℕ}
    (hd : d ∣ primorialExcept z ℓ) :
    apNu d = (1 : ℝ) / d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (primorialExcept_squarefree z ℓ)
  have hnu : ∏ p ∈ d.primeFactors, apNu p = apNu d := by
    rw [← apNu_mult.map_prod_of_subset_primeFactors _ _ subset_rfl,
      Nat.prod_primeFactors_of_squarefree hsq]
  have hden : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  calc
    apNu d = ∏ p ∈ d.primeFactors, apNu p := hnu.symm
    _ = ∏ p ∈ d.primeFactors, (1 : ℝ) / p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      exact apNu_apply_prime (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ d.primeFactors, (1 : ℝ)) /
        (∏ p ∈ d.primeFactors, (p : ℝ)) := by
      rw [Finset.prod_div_distrib]
    _ = (1 : ℝ) / d := by simp [hden]

/-- For coprime `d` and `ℓ`, divisibility by `d` inside a fixed progression
modulo `ℓ` is one residue class modulo `d·ℓ`. -/
theorem primesAP_dvd_filter_eq_crt (x d ℓ a : ℕ) (hcop : d.Coprime ℓ) :
    ((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ] ∧ d ∣ n) =
      ((Finset.Icc 1 x).filter fun n =>
        n ≡ ↑(Nat.chineseRemainder hcop 0 a) [MOD d * ℓ]) := by
  let c := Nat.chineseRemainder hcop 0 a
  have hc0 : (c : ℕ) ≡ 0 [MOD d] := c.prop.1
  have hca : (c : ℕ) ≡ a [MOD ℓ] := c.prop.2
  ext n
  constructor
  · intro hn
    have hndata := Finset.mem_filter.mp hn
    have hnI := hndata.1
    have hnl : n ≡ a [MOD ℓ] := hndata.2.1
    have hnd0 : n ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hndata.2.2
    have hnCd : n ≡ c [MOD d] := hnd0.trans hc0.symm
    have hnCl : n ≡ c [MOD ℓ] := hnl.trans hca.symm
    have hnprod : n ≡ (c : ℕ) [MOD d * ℓ] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hnCd, hnCl⟩
    exact Finset.mem_filter.mpr ⟨hnI, hnprod⟩
  · intro hn
    have hndata := Finset.mem_filter.mp hn
    have hnI := hndata.1
    have hnprod : n ≡ (c : ℕ) [MOD d * ℓ] := hndata.2
    have hpair := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hnprod
    have hnd0 : n ≡ 0 [MOD d] := hpair.1.trans hc0
    have hnl : n ≡ a [MOD ℓ] := hpair.2.trans hca
    exact Finset.mem_filter.mpr ⟨hnI, ⟨hnl, Nat.modEq_zero_iff_dvd.mp hnd0⟩⟩

/-- The progression congruence remainder is at most one point for every sifted
modulus. -/
theorem primesAPBoundingSieve_rem_abs_le_one (x z ℓ a d : ℕ)
    (hℓ : ℓ.Prime) (hdvd : d ∣ primorialExcept z ℓ) :
    |(primesAPBoundingSieve x z ℓ a).rem d| ≤ 1 := by
  classical
  have hnotdvd : ¬ ℓ ∣ d := by
    intro hld
    have hlP : ℓ ∣ primorialExcept z ℓ := hld.trans hdvd
    have hbad := (prime_dvd_primorialExcept_iff hℓ).mp hlP
    exact hbad.2 rfl
  have hcop : d.Coprime ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hnotdvd).symm
  have hdpos : 0 < d := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero (primorialExcept_ne_zero z ℓ) hdvd)
  have hmpos : 0 < d * ℓ := Nat.mul_pos hdpos hℓ.pos
  let c := Nat.chineseRemainder hcop 0 a
  have hfiltereq : ((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ] ∧ d ∣ n) =
      ((Finset.Icc 1 x).filter fun n => n ≡ (c : ℕ) [MOD d * ℓ]) := by
    dsimp [c]
    exact primesAP_dvd_filter_eq_crt x d ℓ a hcop
  have hnu := apNu_eq_inv_of_dvd_primorialExcept hdvd
  have hmean : apNu d * (primesAPBoundingSieve x z ℓ a).totalMass =
      (x : ℝ) / (d * ℓ) := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
    have hl0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓ.pos)
    rw [hnu]
    change (1 : ℝ) / d * ((x : ℝ) / ℓ) = (x : ℝ) / (d * ℓ)
    field_simp [hd0, hl0]
  have hrem0 : (primesAPBoundingSieve x z ℓ a).rem d =
      (((((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ] ∧ d ∣ n).card) : ℝ) -
        apNu d * (primesAPBoundingSieve x z ℓ a).totalMass) := by
    rw [BoundingSieve.rem, primesAPSieve_multSum_eq_card]
    rfl
  have hrem : (primesAPBoundingSieve x z ℓ a).rem d =
      (((((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ] ∧ d ∣ n).card) : ℝ) -
        (x : ℝ) / ((d * ℓ : ℕ) : ℝ)) := by
    rw [hrem0, hmean]
    norm_num
  rw [hrem, hfiltereq]
  exact card_residue_Icc_sub_le_one x (d * ℓ) (c : ℕ) hmpos


/-- The number of primes at most `x` in the progression `a (mod ℓ)`. -/
def primeCountingAP (x ℓ a : ℕ) : ℕ :=
  ((Finset.Icc 0 x).filter fun n => n.Prime ∧ n ≡ a [MOD ℓ]).card

theorem coprime_primorialExcept_of_prime_gt {p z ℓ : ℕ}
    (hp : p.Prime) (hzp : z < p) :
    Nat.Coprime (primorialExcept z ℓ) p := by
  apply Nat.coprime_of_dvd
  intro k hk hkdvd hkp
  have hkle : k ≤ z := ((prime_dvd_primorialExcept_iff hk).mp hkdvd).1
  have heq : k = p := (Nat.prime_dvd_prime_iff_eq hk hp).mp hkp
  omega

theorem primesAPSiftedSum_eq_card (x z ℓ a : ℕ) :
    (primesAPBoundingSieve x z ℓ a).siftedSum =
      (((primesAPSieveSupport x ℓ a).filter fun n =>
        Nat.Coprime (primorialExcept z ℓ) n).card : ℝ) := by
  simp [BoundingSieve.siftedSum, primesAPBoundingSieve]
  exact Finset.sum_boole (fun n => Nat.Coprime (primorialExcept z ℓ) n)
    (primesAPSieveSupport x ℓ a)

/-- Apart from the initial primes up to `z`, every prime in the progression
survives the one-dimensional sieve. -/
theorem primeCountingAP_le_add_one_add_siftedSum (x z ℓ a : ℕ) :
    (primeCountingAP x ℓ a : ℝ) ≤ (z + 1 : ℝ) +
      (primesAPBoundingSieve x z ℓ a).siftedSum := by
  classical
  let S : Finset ℕ := (Finset.Icc 0 x).filter fun n => n.Prime ∧ n ≡ a [MOD ℓ]
  let A : Finset ℕ := S.filter fun n => z < n
  let B : Finset ℕ := (primesAPSieveSupport x ℓ a).filter fun n =>
    Nat.Coprime (primorialExcept z ℓ) n
  have hA_subset_B : A ⊆ B := by
    intro n hn
    have hnA := Finset.mem_filter.mp hn
    have hnS := Finset.mem_filter.mp hnA.1
    have hnI := Finset.mem_Icc.mp hnS.1
    have hnp : n.Prime := hnS.2.1
    have hna : n ≡ a [MOD ℓ] := hnS.2.2
    have hzn : z < n := hnA.2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hnp.one_le, hnI.2⟩, hna⟩
    · exact coprime_primorialExcept_of_prime_gt hnp hzn
  have hS_subset : S ⊆ (Finset.Icc 0 z) ∪ A := by
    intro n hn
    by_cases hzn : z < n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hzn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le n, by omega⟩)
  have hcount_le : primeCountingAP x ℓ a ≤ (z + 1) + B.card := by
    calc
      primeCountingAP x ℓ a = S.card := rfl
      _ ≤ ((Finset.Icc 0 z) ∪ A).card := Finset.card_le_card hS_subset
      _ ≤ (Finset.Icc 0 z).card + A.card := Finset.card_union_le _ _
      _ = (z + 1) + A.card := by
        rw [Nat.card_Icc]
        omega
      _ ≤ (z + 1) + B.card := Nat.add_le_add_left (Finset.card_le_card hA_subset_B) _
  have hreal : (primeCountingAP x ℓ a : ℝ) ≤ (z + 1 : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hcount_le
  rwa [← primesAPSiftedSum_eq_card x z ℓ a] at hreal

/-- The generic Λ² upper-sieve inequality instantiated for primes in a
progression. -/
theorem primeCountingAP_le_lambdaSquared_main_err (x z ℓ a : ℕ)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    (primeCountingAP x ℓ a : ℝ) ≤ (z + 1 : ℝ) +
      (primesAPBoundingSieve x z ℓ a).totalMass *
        (primesAPBoundingSieve x z ℓ a).mainSum (BoundingSieve.lambdaSquared w) +
      (primesAPBoundingSieve x z ℓ a).errSum (BoundingSieve.lambdaSquared w) := by
  have hsieve := (primesAPBoundingSieve x z ℓ a).siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw)
  have hcount := primeCountingAP_le_add_one_add_siftedSum x z ℓ a
  linarith

/-- The exact finite truncated-optimal Selberg upper bound for primes in a
progression. -/
theorem primeCountingAP_le_truncated_optimal_parametric
    (x z ℓ a R : ℕ) (hR : 1 ≤ R) :
    (primeCountingAP x ℓ a : ℝ) ≤ (z + 1 : ℝ) +
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator
        (primesAPBoundingSieve x z ℓ a) R +
      (primesAPBoundingSieve x z ℓ a).errSum
        (BoundingSieve.lambdaSquared
          (truncatedSelbergOptimalLambda (primesAPBoundingSieve x z ℓ a) R)) := by
  let S : BoundingSieve := primesAPBoundingSieve x z ℓ a
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hw : w 1 = 1 := truncatedSelbergOptimalLambda_one S hR
  have hbase := primeCountingAP_le_lambdaSquared_main_err x z ℓ a w hw
  have hmain := mainSum_truncatedSelbergOptimalLambda S hR
  rw [hmain] at hbase
  change (primeCountingAP x ℓ a : ℝ) ≤ (z + 1 : ℝ) +
    S.totalMass * (1 / truncatedSelbergDenominator S R) +
    S.errSum (BoundingSieve.lambdaSquared w) at hbase
  have hmass : S.totalMass * (1 / truncatedSelbergDenominator S R) =
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator S R := by
    change ((x : ℝ) / ℓ) * (1 / truncatedSelbergDenominator S R) = _
    ring
  rw [hmass] at hbase
  exact hbase


/-- The progression-sieve error is polynomial in the weight cutoff.  Since the
congruence remainder is at most one, no divisor-function input is needed. -/
theorem primesAP_errSum_truncatedOptimal_le_sixth_pow
    (x z ℓ a R : ℕ) (hR : 1 ≤ R) (hℓ : ℓ.Prime) :
    (primesAPBoundingSieve x z ℓ a).errSum
        (BoundingSieve.lambdaSquared
          (truncatedSelbergOptimalLambda (primesAPBoundingSieve x z ℓ a) R)) ≤
      (R : ℝ) ^ 6 := by
  classical
  let S : BoundingSieve := primesAPBoundingSieve x z ℓ a
  let P : ℕ := primorialExcept z ℓ
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  let F : Finset ℕ := P.divisors.filter fun d => d ≤ R ^ 2
  have hwabs : ∀ d, |w d| ≤ 1 := fun d =>
    abs_truncatedSelbergOptimalLambda_le_one S hR (d := d)
  have hstart : S.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d ∈ P.divisors, |(BoundingSieve.lambdaSquared w) d| := by
    rw [BoundingSieve.errSum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hddvd : d ∣ P := (Nat.mem_divisors.mp hd).1
    have hrem : |S.rem d| ≤ 1 := by
      change |(primesAPBoundingSieve x z ℓ a).rem d| ≤ 1
      exact primesAPBoundingSieve_rem_abs_le_one x z ℓ a d hℓ hddvd
    calc
      |(BoundingSieve.lambdaSquared w) d| * |S.rem d| ≤
          |(BoundingSieve.lambdaSquared w) d| * 1 :=
        mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
      _ = |(BoundingSieve.lambdaSquared w) d| := mul_one _
  have hsupp : ∀ e, R < e → w e = 0 := fun e he =>
    truncatedSelbergOptimalLambda_eq_zero_of_lt (S := S) he
  have hfiltereq :
      (∑ d ∈ P.divisors, |(BoundingSieve.lambdaSquared w) d|) =
        ∑ d ∈ F, |(BoundingSieve.lambdaSquared w) d| := by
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
  have hcoeff_sq (d : ℕ) :
      |(BoundingSieve.lambdaSquared w) d| ≤ (d : ℝ) ^ 2 := by
    have hcard0 := abs_lambdaSquared_le_card_divisors_sq w hwabs d
    have hcardnat : d.divisors.card ≤ d := Nat.card_divisors_le_self d
    have hcardreal : (d.divisors.card : ℝ) ≤ d := by exact_mod_cast hcardnat
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (d.divisors.card : ℝ))
      hcardreal 2
    exact hcard0.trans hsq
  have hpoint : (∑ d ∈ F, |(BoundingSieve.lambdaSquared w) d|) ≤
      ∑ d ∈ F, (d : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun d hd => ?_
    exact hcoeff_sq d
  have hRpow : (((R ^ 2 : ℕ) : ℝ)) ^ 2 = (R : ℝ) ^ 4 := by
    rw [Nat.cast_pow]
    ring
  have hterm : (∑ d ∈ F, (d : ℝ) ^ 2) ≤ ∑ d ∈ F, (R : ℝ) ^ 4 := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdleNat : d ≤ R ^ 2 := (Finset.mem_filter.mp hd).2
    have hdle : (d : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdleNat
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (d : ℝ)) hdle 2
    calc
      (d : ℝ) ^ 2 ≤ (((R ^ 2 : ℕ) : ℝ)) ^ 2 := hsq
      _ = (R : ℝ) ^ 4 := hRpow
  have hsumconst : (∑ d ∈ F, (R : ℝ) ^ 4) = (F.card : ℝ) * (R : ℝ) ^ 4 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hFsubset : F ⊆ Finset.Icc 1 (R ^ 2) := by
    intro d hd
    have hdP : d ∈ P.divisors := (Finset.mem_filter.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdP
    exact Finset.mem_Icc.mpr ⟨hdpos, (Finset.mem_filter.mp hd).2⟩
  have hFcardnat : F.card ≤ R ^ 2 := by
    have hcard := Finset.card_le_card hFsubset
    rw [Nat.card_Icc] at hcard
    omega
  have hFcardreal : (F.card : ℝ) ≤ (R : ℝ) ^ 2 := by
    have hcast : (F.card : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast hFcardnat
    rw [Nat.cast_pow] at hcast
    exact hcast
  have hR4nonneg : 0 ≤ (R : ℝ) ^ 4 := by positivity
  have hcardmul : (F.card : ℝ) * (R : ℝ) ^ 4 ≤
      (R : ℝ) ^ 2 * (R : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_right hFcardreal hR4nonneg
  calc
    S.errSum (BoundingSieve.lambdaSquared w) ≤
        ∑ d ∈ P.divisors, |(BoundingSieve.lambdaSquared w) d| := hstart
    _ = ∑ d ∈ F, |(BoundingSieve.lambdaSquared w) d| := hfiltereq
    _ ≤ ∑ d ∈ F, (d : ℝ) ^ 2 := hpoint
    _ ≤ ∑ d ∈ F, (R : ℝ) ^ 4 := hterm
    _ = (F.card : ℝ) * (R : ℝ) ^ 4 := hsumconst
    _ ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 4 := hcardmul
    _ = (R : ℝ) ^ 6 := by ring

/-- The completely multiplicative reciprocal weight `1/n`, packaged as an
arithmetic function. -/
noncomputable def apH : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (1 : ℝ) / n
  map_zero' := by simp

theorem apH_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    apH n = (1 : ℝ) / n := by
  simp [apH, hn]

theorem apH_one : apH 1 = 1 := by
  rw [apH_apply_of_ne_zero one_ne_zero]
  norm_num

theorem apH_mul_of_ne_zero {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    apH (m * n) = apH m * apH n := by
  rw [apH_apply_of_ne_zero (mul_ne_zero hm hn), apH_apply_of_ne_zero hm,
    apH_apply_of_ne_zero hn]
  rw [Nat.cast_mul]
  exact (one_div_mul_one_div (m : ℝ) (n : ℝ)).symm

theorem apH_isMultiplicative : apH.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨apH_one, fun hm hn _hmn => apH_mul_of_ne_zero hm hn⟩

theorem apH_prime_pow {p k : ℕ} (hp : p.Prime) :
    apH (p ^ k) = (apNu p) ^ k := by
  rw [apH_apply_of_ne_zero (pow_ne_zero k hp.ne_zero), apNu_apply_prime hp]
  rw [div_pow]
  simp

theorem apH_nonneg (n : ℕ) : 0 ≤ apH n := by
  by_cases hn : n = 0
  · simp [apH, hn]
  · rw [apH_apply_of_ne_zero hn]
    positivity

/-- Divisors of `d^M` whose radical is exactly the squarefree kernel `d`,
weighted by the reciprocal completely multiplicative function. -/
noncomputable def apRadPowerSum (M : ℕ) : ArithmeticFunction ℝ where
  toFun d := ∑ m ∈ (d ^ M).divisors.filter (fun m => d ∣ m), apH m
  map_zero' := by
    apply Finset.sum_eq_zero
    intro m hm
    exfalso
    have hmzero : m = 0 := Nat.eq_zero_of_zero_dvd (Finset.mem_filter.mp hm).2
    have hmpos : 0 < m := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
    omega

theorem apRadPowerSum_apply (M d : ℕ) :
    apRadPowerSum M d = ∑ m ∈ (d ^ M).divisors.filter (fun m => d ∣ m), apH m := rfl

theorem apRadPowerSum_one (M : ℕ) : apRadPowerSum M 1 = 1 := by
  rw [apRadPowerSum_apply]
  simp [apH_one]

theorem ap_dvd_mul_of_coprime_pow_iff {a b u v M : ℕ}
    (hab : a.Coprime b) (hu : u ∣ a ^ M) (hv : v ∣ b ^ M) :
    a * b ∣ u * v ↔ a ∣ u ∧ b ∣ v := by
  constructor
  · intro htotal
    have hcopav : a.Coprime v := by
      have hcopabM : a.Coprime (b ^ M) := hab.pow_right M
      have hcopv_a : v.Coprime a := Nat.Coprime.coprime_dvd_left hv hcopabM.symm
      exact hcopv_a.symm
    have hcopbu : b.Coprime u := by
      have hcopbaM : b.Coprime (a ^ M) := hab.symm.pow_right M
      have hcopu_b : u.Coprime b := Nat.Coprime.coprime_dvd_left hu hcopbaM.symm
      exact hcopu_b.symm
    constructor
    · have ha_uv : a ∣ u * v := (dvd_mul_right a b).trans htotal
      exact hcopav.dvd_of_dvd_mul_right ha_uv
    · have hb_uv : b ∣ u * v := (dvd_mul_left b a).trans htotal
      exact hcopbu.dvd_of_dvd_mul_left hb_uv
  · rintro ⟨hau, hbv⟩
    exact mul_dvd_mul hau hbv

theorem apRadPowerSum_mul_of_coprime (M : ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    apRadPowerSum M (a * b) = apRadPowerSum M a * apRadPowerSum M b := by
  let A : Finset ℕ := (a ^ M).divisors
  let B : Finset ℕ := (b ^ M).divisors
  have hcop : (a ^ M).Coprime (b ^ M) := hab.pow M M
  rw [apRadPowerSum_apply, apRadPowerSum_apply, apRadPowerSum_apply]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [mul_pow, hcop.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (A ×ˢ B).attach, if a * b ∣ x.1.1 * x.1.2 then apH (x.1.1 * x.1.2) else 0) =
    (∑ u ∈ A, if a ∣ u then apH u else 0) * (∑ v ∈ B, if b ∣ v then apH v else 0)
  rw [Finset.sum_attach (A ×ˢ B)
    (fun x : ℕ × ℕ => if a * b ∣ x.1 * x.2 then apH (x.1 * x.2) else 0)]
  trans ∑ x ∈ A ×ˢ B,
    (if a ∣ x.1 then apH x.1 else 0) * (if b ∣ x.2 then apH x.2 else 0)
  · refine Finset.sum_congr rfl fun x hx => ?_
    have huA : x.1 ∈ A := (Finset.mem_product.mp hx).1
    have hvB : x.2 ∈ B := (Finset.mem_product.mp hx).2
    have hu0 : x.1 ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors huA)
    have hv0 : x.2 ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hvB)
    have hudvd : x.1 ∣ a ^ M := (Nat.mem_divisors.mp huA).1
    have hvdvd : x.2 ∣ b ^ M := (Nat.mem_divisors.mp hvB).1
    have hdvdiff := ap_dvd_mul_of_coprime_pow_iff hab hudvd hvdvd
    have hh : apH (x.1 * x.2) = apH x.1 * apH x.2 :=
      apH_mul_of_ne_zero hu0 hv0
    by_cases hau : a ∣ x.1 <;> by_cases hbv : b ∣ x.2 <;>
      simp [hdvdiff, hau, hbv, hh]
  · rw [Finset.sum_product]
    exact (Finset.sum_mul_sum A B
      (fun u => if a ∣ u then apH u else 0)
      (fun v => if b ∣ v then apH v else 0)).symm

theorem apRadPowerSum_isMultiplicative (M : ℕ) :
    (apRadPowerSum M).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨apRadPowerSum_one M,
    fun hm hn hmn => apRadPowerSum_mul_of_coprime M hm hn hmn⟩

theorem apRadPowerSum_eq_prod_primeFactors (M : ℕ) {d : ℕ} (hsq : Squarefree d) :
    apRadPowerSum M d = ∏ p ∈ d.primeFactors, apRadPowerSum M p := by
  exact ((apRadPowerSum_isMultiplicative M).prod_primeFactors hsq).symm

theorem apRadPowerSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    apRadPowerSum M p = ∑ k ∈ Finset.range M, (apNu p) ^ (k + 1) := by
  rw [apRadPowerSum_apply, Finset.sum_filter]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ']
  have h0 : (if p ∣ p ^ 0 then apH (p ^ 0) else 0) = 0 := by
    rw [pow_zero]
    exact ite_eq_right hp.not_dvd_one
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  rw [ite_eq_left hdvd, apH_prime_pow hp]

theorem apRadPowerSum_nonneg (M d : ℕ) : 0 ≤ apRadPowerSum M d := by
  rw [apRadPowerSum_apply]
  exact Finset.sum_nonneg fun m hm => apH_nonneg m

theorem sum_apNu_pow_succ_le_div_one_sub (M : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.range M, (apNu p) ^ (k + 1)) ≤ apNu p / (1 - apNu p) := by
  have hnonneg : 0 ≤ apNu p := le_of_lt (apNu_pos_of_prime hp)
  have hlt : apNu p < 1 := apNu_lt_one_of_prime hp
  have hgeo : (∑ k ∈ Finset.Ico 1 (M + 1), (apNu p) ^ k) ≤
      (apNu p) ^ 1 / (1 - apNu p) :=
    geom_sum_Ico_le_of_lt_one hnonneg hlt
  rw [Finset.sum_Ico_eq_sum_range] at hgeo
  simpa [pow_one, add_comm] using hgeo


theorem primesAPBoundingSieve_selbergTerms_eq_prod {x z ℓ a d : ℕ}
    (hd : d ∣ primorialExcept z ℓ) :
    (primesAPBoundingSieve x z ℓ a).selbergTerms d =
      ∏ p ∈ d.primeFactors, apNu p / (1 - apNu p) := by
  have hnu : ∏ p ∈ d.primeFactors, apNu p = apNu d :=
    (primesAPBoundingSieve x z ℓ a).prod_primeFactors_nu hd
  rw [BoundingSieve.selbergTerms_apply (s := primesAPBoundingSieve x z ℓ a) d]
  change apNu d * ∏ p ∈ d.primeFactors, (1 - apNu p)⁻¹ =
    ∏ p ∈ d.primeFactors, apNu p / (1 - apNu p)
  rw [← hnu, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [div_eq_mul_inv]

/-- The finite radical expansion is bounded by the Selberg terms of the
progression sieve. -/
theorem apRadPowerSum_le_primesAPSelbergTerms (M x z ℓ a : ℕ) {d : ℕ}
    (hd : d ∣ primorialExcept z ℓ) :
    apRadPowerSum M d ≤ (primesAPBoundingSieve x z ℓ a).selbergTerms d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (primorialExcept_squarefree z ℓ)
  rw [apRadPowerSum_eq_prod_primeFactors M hsq,
    primesAPBoundingSieve_selbergTerms_eq_prod hd]
  refine Finset.prod_le_prod₀ (fun p hp => apRadPowerSum_nonneg M p) fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [apRadPowerSum_prime M hpp]
  exact sum_apNu_pow_succ_le_div_one_sub M hpp

/-- Positive squarefree integers up to `R` not divisible by `ℓ`. -/
def apSquarefreeUpto (R ℓ : ℕ) : Finset ℕ :=
  (sgSquarefreeUpto R).filter fun d => ¬ ℓ ∣ d

theorem dvd_primorialExcept_of_squarefree_le_notdvd {d z ℓ : ℕ}
    (hsq : Squarefree d) (hdz : d ≤ z) (hnot : ¬ ℓ ∣ d) :
    d ∣ primorialExcept z ℓ := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  refine Finset.prod_dvd_prod_of_subset d.primeFactors
    ((Finset.range (z + 1)).filter fun p => p.Prime ∧ p ≠ ℓ) id ?_
  intro p hp
  have hpdata := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hpdata.1
  have hpdvd : p ∣ d := hpdata.2.1
  have hdpos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hple : p ≤ z := (Nat.le_of_dvd hdpos hpdvd).trans hdz
  have hpne : p ≠ ℓ := by
    intro hp_eq
    subst p
    exact hnot hpdvd
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hpprime, hpne⟩⟩

/-- For sufficiently high sifted height, the truncated progression-sieve
denominator is the sum over squarefree integers not divisible by `ℓ`. -/
theorem truncatedSelbergDenominator_primesAP_eq_sum_squarefree_except
    (x z ℓ a R : ℕ) (hℓ : ℓ.Prime) (hz : R ≤ z) :
    truncatedSelbergDenominator (primesAPBoundingSieve x z ℓ a) R =
      ∑ d ∈ apSquarefreeUpto R ℓ,
        (primesAPBoundingSieve x z ℓ a).selbergTerms d := by
  have hset : (primorialExcept z ℓ).divisors.filter (fun d => d ≤ R) =
      apSquarefreeUpto R ℓ := by
    ext d
    constructor
    · intro hd
      have hddvd : d ∣ primorialExcept z ℓ :=
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdle : d ≤ R := (Finset.mem_filter.mp hd).2
      have hsq : Squarefree d :=
        Squarefree.squarefree_of_dvd hddvd (primorialExcept_squarefree z ℓ)
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hnot : ¬ ℓ ∣ d := by
        intro hld
        have hlP : ℓ ∣ primorialExcept z ℓ := hld.trans hddvd
        have hbad := (prime_dvd_primorialExcept_iff hℓ).mp hlP
        exact hbad.2 rfl
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, hsq⟩, hnot⟩
    · intro hd
      have houter := Finset.mem_filter.mp hd
      have hdata := Finset.mem_filter.mp houter.1
      have hdpos : 0 < d := (Finset.mem_Icc.mp hdata.1).1
      have hdle : d ≤ R := (Finset.mem_Icc.mp hdata.1).2
      have hsq : Squarefree d := hdata.2
      have hddvd : d ∣ primorialExcept z ℓ :=
        dvd_primorialExcept_of_squarefree_le_notdvd hsq (hdle.trans hz) houter.2
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hddvd, primorialExcept_ne_zero z ℓ⟩, hdle⟩
  unfold truncatedSelbergDenominator truncatedSelbergCarrier
  change (∑ d ∈ (primorialExcept z ℓ).divisors.filter (fun d => d ≤ R),
      (primesAPBoundingSieve x z ℓ a).selbergTerms d) = _
  rw [hset]


theorem Icc_notdvd_subset_biUnion_powerBlock_except (R ℓ : ℕ) :
    ((Finset.Icc 1 R).filter fun n => ¬ ℓ ∣ n) ⊆ (apSquarefreeUpto R ℓ).biUnion
      (fun d => (d ^ R).divisors.filter (fun n => d ∣ n)) := by
  intro n hn
  have hnnot : ¬ ℓ ∣ n := (Finset.mem_filter.mp hn).2
  have hnI := Finset.mem_filter.mp hn |>.1
  have hnpos : 0 < n := (Finset.mem_Icc.mp hnI).1
  have hnR : n ≤ R := (Finset.mem_Icc.mp hnI).2
  let d : ℕ := sgRad n
  have hdpos : 0 < d := sgRad_pos n
  have hdle : d ≤ R := (sgRad_le_of_pos hnpos).trans hnR
  have hdnot : ¬ ℓ ∣ d := by
    intro hld
    exact hnnot (hld.trans (sgRad_dvd n))
  have hdmem : d ∈ apSquarefreeUpto R ℓ := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, sgRad_squarefree n⟩, hdnot⟩
  exact Finset.mem_biUnion.mpr ⟨d, hdmem, mem_powerBlock_sgRad hnpos hnR⟩

theorem sum_apH_Icc_notdvd_le_sum_squarefree_radPowerSum_except
    (R ℓ : ℕ) (hR : 1 ≤ R) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), apH n) ≤
      ∑ d ∈ apSquarefreeUpto R ℓ, apRadPowerSum R d := by
  let block : ℕ → Finset ℕ := fun d => (d ^ R).divisors.filter (fun n => d ∣ n)
  have hpair : (↑(apSquarefreeUpto R ℓ) : Set ℕ).PairwiseDisjoint block := by
    intro d hd e he hne
    have hddata := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    have hedata := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    exact disjoint_powerBlock_of_ne (by omega)
      (ne_of_gt (Finset.mem_Icc.mp hddata.1).1)
      (ne_of_gt (Finset.mem_Icc.mp hedata.1).1)
      hddata.2 hedata.2 hne
  have hsumsubset :=
    Finset.sum_le_sum_of_subset_of_nonneg (Icc_notdvd_subset_biUnion_powerBlock_except R ℓ)
      (fun i hi hit => apH_nonneg i)
  calc
    (∑ n ∈ (Finset.Icc 1 R).filter fun n => ¬ ℓ ∣ n, apH n) ≤
        ∑ n ∈ (apSquarefreeUpto R ℓ).biUnion block, apH n := hsumsubset
    _ = ∑ d ∈ apSquarefreeUpto R ℓ, ∑ n ∈ block d, apH n :=
        Finset.sum_biUnion hpair
    _ = ∑ d ∈ apSquarefreeUpto R ℓ, apRadPowerSum R d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rfl

theorem sum_squarefree_radPowerSum_le_truncatedSelbergDenominator_primesAP
    (x z ℓ a R : ℕ) (hℓ : ℓ.Prime) (hz : R ≤ z) :
    (∑ d ∈ apSquarefreeUpto R ℓ, apRadPowerSum R d) ≤
      truncatedSelbergDenominator (primesAPBoundingSieve x z ℓ a) R := by
  rw [truncatedSelbergDenominator_primesAP_eq_sum_squarefree_except x z ℓ a R hℓ hz]
  refine Finset.sum_le_sum fun d hd => ?_
  have houter := Finset.mem_filter.mp hd
  have hdata := Finset.mem_filter.mp houter.1
  have hsq : Squarefree d := hdata.2
  have hdle : d ≤ R := (Finset.mem_Icc.mp hdata.1).2
  exact apRadPowerSum_le_primesAPSelbergTerms R x z ℓ a
    (dvd_primorialExcept_of_squarefree_le_notdvd hsq (hdle.trans hz) houter.2)

/-- The radical-expansion lower bound for the progression-sieve denominator,
before the final harmonic estimate. -/
theorem sum_apH_Icc_notdvd_le_truncatedSelbergDenominator_primesAP
    (x z ℓ a R : ℕ) (hℓ : ℓ.Prime) (hz : R ≤ z) (hR : 1 ≤ R) :
    (∑ n ∈ (Finset.Icc 1 R).filter fun n => ¬ ℓ ∣ n, apH n) ≤
      truncatedSelbergDenominator (primesAPBoundingSieve x z ℓ a) R := by
  exact (sum_apH_Icc_notdvd_le_sum_squarefree_radPowerSum_except R ℓ hR).trans
    (sum_squarefree_radPowerSum_le_truncatedSelbergDenominator_primesAP x z ℓ a R hℓ hz)


/-- The multiples of `ℓ` up to `R`, reindexed by their quotients. -/
theorem Icc_filter_dvd_eq_image_mul (R ℓ : ℕ) (hℓ : 0 < ℓ) :
    ((Finset.Icc 1 R).filter fun n => ℓ ∣ n) =
      (Finset.Icc 1 (R / ℓ)).image (fun m => ℓ * m) := by
  ext n
  constructor
  · intro hn
    have hndata := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hndata.1
    rcases hndata.2 with ⟨m, rfl⟩
    have hnpos : 0 < ℓ * m := hnI.1
    have hmpos : 0 < m := pos_of_mul_pos_right hnpos (Nat.zero_le ℓ)
    have hmleprod : m * ℓ ≤ R := by
      rw [mul_comm]
      exact hnI.2
    have hmle : m ≤ R / ℓ := (Nat.le_div_iff_mul_le hℓ).mpr hmleprod
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hmpos, hmle⟩, rfl⟩
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    have hmI := Finset.mem_Icc.mp hm
    have hmleprod : m * ℓ ≤ R := (Nat.le_div_iff_mul_le hℓ).mp hmI.2
    have hle : ℓ * m ≤ R := by
      rw [mul_comm]
      exact hmleprod
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hℓ hmI.1, hle⟩, dvd_mul_right ℓ m⟩

theorem sum_inv_Icc_dvd_eq_sum_inv_mul (R ℓ : ℕ) (hℓ : 0 < ℓ) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => ℓ ∣ n), (1 : ℝ) / n) =
      ∑ m ∈ Finset.Icc 1 (R / ℓ), (1 : ℝ) / (ℓ * m) := by
  rw [Icc_filter_dvd_eq_image_mul R ℓ hℓ]
  simpa [Nat.cast_mul] using Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / n)
    (s := Finset.Icc 1 (R / ℓ)) (g := fun m : ℕ => ℓ * m)
    (fun u hu v hv huv => Nat.mul_left_cancel hℓ huv)

/-- Decompose the reciprocal sum over integers not divisible by `ℓ` from the
full harmonic sum and the reciprocal sum over multiples of `ℓ`. -/
theorem sum_inv_Icc_notdvd_eq_sub (R ℓ : ℕ) (hℓ : 0 < ℓ) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), (1 : ℝ) / n) =
      (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) -
        ∑ m ∈ Finset.Icc 1 (R / ℓ), (1 : ℝ) / (ℓ * m) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R)
    (fun n => ℓ ∣ n) (fun n => (1 : ℝ) / n)
  have hmult := sum_inv_Icc_dvd_eq_sum_inv_mul R ℓ hℓ
  linarith


theorem harmonic_real_eq_sum_Icc (R : ℕ) :
    (harmonic R : ℝ) = ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem sum_inv_mul_eq_inv_mul_sum (q ℓ : ℕ) :
    (∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (ℓ * m)) =
      (1 / (ℓ : ℝ)) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  exact (one_div_mul_one_div (ℓ : ℝ) (m : ℝ)).symm

theorem log_natDiv_le_log (R ℓ : ℕ) (hR : 1 ≤ R) :
    Real.log ((R / ℓ : ℕ) : ℝ) ≤ Real.log R := by
  by_cases hq : R / ℓ = 0
  · rw [hq]
    have hlognonneg : 0 ≤ Real.log (R : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hR)
    simpa using hlognonneg
  · have hqpos : (0 : ℝ) < ((R / ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hq
    have hqle : ((R / ℓ : ℕ) : ℝ) ≤ R := by
      exact_mod_cast Nat.div_le_self R ℓ
    exact Real.log_le_log hqpos hqle

/-- The explicit harmonic lower bound for integers prime to the progression
modulus.  This is the final elementary input in the denominator estimate. -/
theorem sum_inv_notdvd_ge_one_sub_inv_mul_log_sub_one (R ℓ : ℕ)
    (hR : 1 ≤ R) (hℓ : 0 < ℓ) :
    (1 - (1 : ℝ) / ℓ) * Real.log R - 1 ≤
      ∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), (1 : ℝ) / n := by
  let q : ℕ := R / ℓ
  have hdecomp := sum_inv_Icc_notdvd_eq_sub R ℓ hℓ
  have htotal_harm : (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) = (harmonic R : ℝ) := by
    rw [← harmonic_real_eq_sum_Icc R]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast lt_of_lt_of_le zero_lt_one hR
  have hlogmono : Real.log (R : ℝ) ≤ Real.log ((R + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log hRpos ?_
    exact_mod_cast Nat.le_succ R
  have hlogharm := log_add_one_le_harmonic R
  have htotal_lower : Real.log (R : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n := by
    rw [htotal_harm]
    exact hlogmono.trans hlogharm
  have hqsum_harm : (∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / m) = (harmonic q : ℝ) := by
    rw [← harmonic_real_eq_sum_Icc q]
  have hqbase0 : (harmonic q : ℝ) ≤ 1 + Real.log (q : ℝ) :=
    harmonic_le_one_add_log q
  have hqbase : (∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / m) ≤
      1 + Real.log (q : ℝ) := by
    rw [hqsum_harm]
    exact hqbase0
  have hqlog : Real.log (q : ℝ) ≤ Real.log (R : ℝ) := by
    dsimp [q]
    exact log_natDiv_le_log R ℓ hR
  have hqsumR : (∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / m) ≤
      1 + Real.log (R : ℝ) := hqbase.trans (by linarith)
  have hfactor : (∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (ℓ * m)) =
      (1 / (ℓ : ℝ)) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / m :=
    sum_inv_mul_eq_inv_mul_sum q ℓ
  have hinvnonneg : 0 ≤ (1 : ℝ) / ℓ := by positivity
  have hmult_upper : (∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (ℓ * m)) ≤
      (1 / (ℓ : ℝ)) * (1 + Real.log (R : ℝ)) := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hqsumR hinvnonneg
  have hrough0 : Real.log (R : ℝ) -
        (1 / (ℓ : ℝ)) * (1 + Real.log (R : ℝ)) ≤
      (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) -
        ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (ℓ * m) := by
    linarith
  have hrough : (1 - (1 : ℝ) / ℓ) * Real.log R - (1 : ℝ) / ℓ ≤
      (∑ n ∈ (Finset.Icc 1 R).filter fun n => ¬ ℓ ∣ n, (1 : ℝ) / n) := by
    rw [hdecomp]
    have hrough0' : (1 - (1 : ℝ) / ℓ) * Real.log R - (1 : ℝ) / ℓ ≤
        (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) -
          ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (ℓ * m) := by
      convert hrough0 using 1
      ring
    exact hrough0'
  have hinvle : (1 : ℝ) / ℓ ≤ 1 := by
    have hlpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have hlone : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    rw [div_le_iff₀ hlpos]
    simpa using hlone
  have htarget : (1 - (1 : ℝ) / ℓ) * Real.log R - 1 ≤
      (1 - (1 : ℝ) / ℓ) * Real.log R - (1 : ℝ) / ℓ := by
    linarith
  exact htarget.trans hrough


theorem sum_apH_Icc_notdvd_eq_sum_inv (R ℓ : ℕ) :
    (∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), apH n) =
      ∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), (1 : ℝ) / n := by
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  exact apH_apply_of_ne_zero (Nat.ne_of_gt hnpos)

/-- The Selberg denominator for the progression sieve has the explicit
logarithmic lower bound needed for Brun--Titchmarsh. -/
theorem truncatedSelbergDenominator_primesAP_ge_log
    (x z ℓ a R : ℕ) (hℓ : ℓ.Prime) (hz : R ≤ z) (hR : 1 ≤ R) :
    (1 - (1 : ℝ) / ℓ) * Real.log R - 1 ≤
      truncatedSelbergDenominator (primesAPBoundingSieve x z ℓ a) R := by
  have hh := sum_inv_notdvd_ge_one_sub_inv_mul_log_sub_one R ℓ hR hℓ.pos
  have heq := sum_apH_Icc_notdvd_eq_sum_inv R ℓ
  calc
    (1 - (1 : ℝ) / ℓ) * Real.log R - 1 ≤
        ∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), (1 : ℝ) / n := hh
    _ = ∑ n ∈ (Finset.Icc 1 R).filter (fun n => ¬ ℓ ∣ n), apH n := heq.symm
    _ ≤ truncatedSelbergDenominator (primesAPBoundingSieve x z ℓ a) R :=
        sum_apH_Icc_notdvd_le_truncatedSelbergDenominator_primesAP x z ℓ a R hℓ hz hR


/-- A dyadic seventh root used as the Selberg truncation parameter. -/
def apSeventhDyadic (q : ℕ) : ℕ :=
  2 ^ (Nat.log 2 q / 7)

theorem apSeventhDyadic_pos (q : ℕ) : 0 < apSeventhDyadic q := by
  unfold apSeventhDyadic
  positivity

theorem apSeventhDyadic_pow_seven_le (q : ℕ) (hq : 0 < q) :
    apSeventhDyadic q ^ 7 ≤ q := by
  let n : ℕ := Nat.log 2 q
  let e : ℕ := n / 7
  have h7e : 7 * e ≤ n := by
    dsimp [e]
    rw [mul_comm]
    exact Nat.div_mul_le_self n 7
  calc
    apSeventhDyadic q ^ 7 = (2 ^ e) ^ 7 := rfl
    _ = 2 ^ (7 * e) := by
      rw [mul_comm 7 e, ← pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h7e
    _ ≤ q := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq)

/-- The logarithm of the dyadic seventh root is asymptotic to one seventh of
`log q`, with an explicit unit loss. -/
theorem log_apSeventhDyadic_ge (q : ℕ) (hq : 0 < q) :
    (1 / 7 : ℝ) * Real.log q - 1 ≤ Real.log (apSeventhDyadic q) := by
  let n : ℕ := Nat.log 2 q
  let e : ℕ := n / 7
  have hqpowNat : q < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hqposR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqpow : (q : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hqpowNat
  have hloglt : Real.log (q : ℝ) < ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log hqposR hqpow
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow] at h
    simpa using h
  have hdm : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
  have hmod : n % 7 < 7 := Nat.mod_lt n (by norm_num)
  have hnlt : n + 1 ≤ 7 * (e + 1) := by
    dsimp [e]
    omega
  have hnltR : (((n + 1 : ℕ) : ℝ)) ≤ 7 * ((e + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnlt
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul := mul_le_mul_of_nonneg_right hnltR hlog2pos.le
  have hmain : Real.log (q : ℝ) < 7 * ((e + 1 : ℕ) : ℝ) * Real.log 2 :=
    lt_of_lt_of_le hloglt hmul
  have hlog2lt1 : Real.log 2 < 1 :=
    lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num)
  have hscale := mul_lt_mul_of_pos_left hmain (by norm_num : 0 < (1 / 7 : ℝ))
  have hrhs : (1 / 7 : ℝ) * (7 * (((e + 1 : ℕ) : ℝ)) * Real.log 2) =
      (((e + 1 : ℕ) : ℝ)) * Real.log 2 := by
    ring
  have hdiv0 : (1 / 7 : ℝ) * Real.log (q : ℝ) <
      (((e + 1 : ℕ) : ℝ)) * Real.log 2 := by
    rwa [hrhs] at hscale
  have hdiv : (1 / 7 : ℝ) * Real.log (q : ℝ) <
      (e : ℝ) * Real.log 2 + Real.log 2 := by
    have hcast : (((e + 1 : ℕ) : ℝ)) = (e : ℝ) + 1 := by norm_num
    rw [hcast, add_mul, one_mul] at hdiv0
    exact hdiv0
  have hrootlog : Real.log (apSeventhDyadic q : ℝ) = (e : ℝ) * Real.log 2 := by
    unfold apSeventhDyadic
    dsimp [e]
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow]
  linarith

/-- A general consequence of `log t ≤ t - 1`, useful for comparing fractional
powers with logarithms. -/
theorem log_le_rpow_div {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    Real.log u ≤ δ⁻¹ * u ^ δ := by
  have hlogpow : Real.log (u ^ δ) = δ * Real.log u := Real.log_rpow hu δ
  have hbase0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  have hbase : δ * Real.log u ≤ u ^ δ := by
    linarith
  have hscale := mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hδ.le)
  have hid : δ⁻¹ * (δ * Real.log u) = Real.log u := by
    field_simp [hδ.ne']
  calc
    Real.log u = δ⁻¹ * (δ * Real.log u) := hid.symm
    _ ≤ δ⁻¹ * u ^ δ := hscale

end PsiQ2









