import PsiQ2.SophieGermain.DenominatorBound
import Mathlib.NumberTheory.Harmonic.Bounds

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
end PsiQ2


