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

end PsiQ2

