import PsiQ2.SophieGermain.Conjecture
import PsiQ2.SophieGermain.Admissibility
import PsiQ2.SophieGermain.CRT
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Primorial

/-!
# The Sophie Germain polynomial sieve

This file puts the congruence sieve for `n(2n+1)` into mathlib's
`BoundingSieve`/`SelbergSieve` framework.  It also proves the exact counting
link between Sophie Germain primes and the sifted support, and instantiates the
generic upper-bound sieve inequality.

No main-term or error-term estimate is asserted in this file.  Those estimates
are the remaining analytic content of the sieve programme.
-/

noncomputable section

namespace PsiQ2

open ArithmeticFunction

/-- The multiplicative local density for the congruence sieve on `n(2n+1)`. -/
noncomputable def sgNu : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p => if p = 2 then (1 : ℝ) / 2 else 2 / p

theorem sgNu_mult : sgNu.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem sgNu_apply_prime {p : ℕ} (hp : p.Prime) :
    sgNu p = if p = 2 then (1 : ℝ) / 2 else 2 / p := by
  unfold sgNu
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]

theorem sgNu_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < sgNu p := by
  rw [sgNu_apply_prime hp]
  split_ifs with hp2
  · norm_num
  · have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact div_pos zero_lt_two hppos

theorem sgNu_lt_one_of_prime {p : ℕ} (hp : p.Prime) : sgNu p < 1 := by
  rw [sgNu_apply_prime hp]
  split_ifs with hp2
  · norm_num
  · have hp3 : 3 ≤ p := by
      have hp2le := hp.two_le
      omega
    have hp2real : (2 : ℝ) < p := by
      have hp3real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith
    have hppos : (0 : ℝ) < p := by linarith
    rw [div_lt_iff₀ hppos]
    simpa using hp2real

theorem sgNu_prime_eq_sgLocalDensity {p : ℕ} [Fact p.Prime] :
    sgNu p = sgLocalDensity p := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst p
    rw [sgNu_apply_prime hp, ite_eq_left rfl, sgLocalDensity_two]
  · rw [sgNu_apply_prime hp, ite_eq_right hp2, sgLocalDensity_of_odd_prime hp2]

theorem sgNu_prime_eq_rootcount_div {p : ℕ} (hp : p.Prime) :
    sgNu p = (sgZModRootCount p : ℝ) / p := by
  rw [sgNu_apply_prime hp, sgZModRootCount_prime hp]
  split_ifs with hp2
  · subst p
    norm_num
  · rfl

/-- For divisors of the sieve modulus, the sieve density is exactly the root
count modulo `d` divided by `d`. -/
theorem sgNu_eq_prod_rootcount_div_of_dvd_primorial {d z : ℕ}
    (hd : d ∣ primorial z) :
    sgNu d = (∏ p ∈ d.primeFactors, (sgZModRootCount p : ℝ)) / d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (squarefree_primorial z)
  have hnu : ∏ p ∈ d.primeFactors, sgNu p = sgNu d := by
    rw [← sgNu_mult.map_prod_of_subset_primeFactors _ _ subset_rfl,
      Nat.prod_primeFactors_of_squarefree hsq]
  calc
    sgNu d = ∏ p ∈ d.primeFactors, sgNu p := hnu.symm
    _ = ∏ p ∈ d.primeFactors, (sgZModRootCount p : ℝ) / p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      exact sgNu_prime_eq_rootcount_div ((Nat.mem_primeFactors.mp hp).1)
    _ = (∏ p ∈ d.primeFactors, (sgZModRootCount p : ℝ)) /
        (∏ p ∈ d.primeFactors, (p : ℝ)) := by
      rw [Finset.prod_div_distrib]
    _ = (∏ p ∈ d.primeFactors, (sgZModRootCount p : ℝ)) / d := by
      have hden : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      rw [hden]


/-- The support of the polynomial sieve: values `n(2n+1)` for `1 ≤ n ≤ x`. -/
def sgSieveSupport (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).image fun n => n * (2 * n + 1)

theorem sgSieveMap_strictMono : StrictMono fun n : ℕ => n * (2 * n + 1) := by
  intro a b hab
  nlinarith

theorem card_sgSieveSupport (x : ℕ) : (sgSieveSupport x).card = x := by
  unfold sgSieveSupport
  rw [Finset.card_image_of_injective _ sgSieveMap_strictMono.injective, Nat.card_Icc]
  omega

/-- The Sophie Germain polynomial congruence sieve, before a level is chosen. -/
noncomputable def sgBoundingSieve (x z : ℕ) : BoundingSieve where
  support := sgSieveSupport x
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := x
  nu := sgNu
  nu_mult := sgNu_mult
  nu_pos_of_prime := fun p hp _ => sgNu_pos_of_prime (p := p) hp
  nu_lt_one_of_prime := fun p hp _ => sgNu_lt_one_of_prime (p := p) hp

theorem sgSiftedSum_eq_card (x z : ℕ) :
    (sgBoundingSieve x z).siftedSum =
      (((sgSieveSupport x).filter fun m => Nat.Coprime (primorial z) m).card : ℝ) := by
  simp [BoundingSieve.siftedSum, sgBoundingSieve]
  exact Finset.sum_boole (fun m => Nat.Coprime (primorial z) m) (sgSieveSupport x)

theorem sgSieve_sum_weights_eq_totalMass (x z : ℕ) :
    ∑ n ∈ (sgBoundingSieve x z).support, (sgBoundingSieve x z).weights n =
      (sgBoundingSieve x z).totalMass := by
  simp [sgBoundingSieve, card_sgSieveSupport]

/-- The divisibility sum in the sieve is exactly the number of inputs `n ≤ x`
for which `d` divides the polynomial value `n(2n+1)`. -/
theorem sgSieve_multSum_eq_card (x z d : ℕ) :
    (sgBoundingSieve x z).multSum d =
      (((Finset.Icc 1 x).filter fun n => d ∣ n * (2 * n + 1)).card : ℝ) := by
  simp [BoundingSieve.multSum, sgBoundingSieve]
  unfold sgSieveSupport
  rw [Finset.filter_image, Finset.card_image_of_injective _ sgSieveMap_strictMono.injective]

theorem coprime_primorial_sgMap_of_sophieGermain {p z : ℕ}
    (hsg : IsSophieGermain p) (hzp : z < p) :
    Nat.Coprime (primorial z) (p * (2 * p + 1)) := by
  apply Nat.coprime_of_dvd
  intro k hk hkdvd hkm
  have hkle : k ≤ z := hk.dvd_primorial_iff.mp hkdvd
  rcases hk.dvd_or_dvd hkm with hkp | hkq
  · have heq : k = p := (Nat.prime_dvd_prime_iff_eq hk hsg.1).mp hkp
    omega
  · have heq : k = 2 * p + 1 := (Nat.prime_dvd_prime_iff_eq hk hsg.2).mp hkq
    omega

/-- Every Sophie Germain prime larger than the sieve height survives the
sifting process, up to the bounded number of small primes.  This is the exact
counting link between `piSG` and the Selberg sieve support. -/
theorem piSG_le_add_one_add_siftedSum (x z : ℕ) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) + (sgBoundingSieve x z).siftedSum := by
  let S : Finset ℕ := (Finset.Icc 0 x).filter IsSophieGermain
  let A : Finset ℕ := S.filter fun p => z < p
  let f : ℕ → ℕ := fun n => n * (2 * n + 1)
  let B : Finset ℕ := (sgSieveSupport x).filter fun m => Nat.Coprime (primorial z) m
  have hf_inj : Function.Injective f := sgSieveMap_strictMono.injective
  have himage_subset : A.image f ⊆ B := by
    intro m hm
    obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hm
    have hpS := (Finset.mem_filter.mp hpA).1
    have hzp : z < p := (Finset.mem_filter.mp hpA).2
    have hpSx := Finset.mem_filter.mp hpS
    have hpx : p ≤ x := (Finset.mem_Icc.mp hpSx.1).2
    have hsg : IsSophieGermain p := hpSx.2
    apply Finset.mem_filter.mpr
    constructor
    · unfold sgSieveSupport
      apply Finset.mem_image.mpr
      refine ⟨p, ?_, rfl⟩
      exact Finset.mem_Icc.mpr ⟨hsg.1.one_le, hpx⟩
    · exact coprime_primorial_sgMap_of_sophieGermain hsg hzp
  have hA_le_B : A.card ≤ B.card := by
    rw [← Finset.card_image_of_injective A hf_inj]
    exact Finset.card_le_card himage_subset
  have hS_subset : S ⊆ (Finset.Icc 0 z) ∪ A := by
    intro p hp
    have hpS := Finset.mem_filter.mp hp
    by_cases hzp : z < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hzp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le p, by omega⟩)
  have hpi_le : piSG x ≤ (z + 1) + B.card := by
    calc
      piSG x = S.card := rfl
      _ ≤ ((Finset.Icc 0 z) ∪ A).card := Finset.card_le_card hS_subset
      _ ≤ (Finset.Icc 0 z).card + A.card := Finset.card_union_le _ _
      _ = (z + 1) + A.card := by
        rw [Nat.card_Icc]
        omega
      _ ≤ (z + 1) + B.card := Nat.add_le_add_left hA_le_B _
  have hreal : (piSG x : ℝ) ≤ (z + 1 : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hpi_le
  rwa [← sgSiftedSum_eq_card x z] at hreal

/-- The generic Λ² upper-sieve inequality instantiated for the Sophie Germain
polynomial sieve.  The main and error sums are intentionally unevaluated here;
estimating them is the subsequent sieve-theoretic work. -/
theorem piSG_le_lambdaSquared_main_err (x z : ℕ) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (piSG x : ℝ) ≤ (z + 1 : ℝ) +
      (sgBoundingSieve x z).totalMass *
        (sgBoundingSieve x z).mainSum (BoundingSieve.lambdaSquared w) +
      (sgBoundingSieve x z).errSum (BoundingSieve.lambdaSquared w) := by
  have hsieve := (sgBoundingSieve x z).siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw)
  have hcount := piSG_le_add_one_add_siftedSum x z
  linarith

/-- The corresponding Selberg sieve at level `D`. -/
noncomputable def sgSelbergSieve (x z : ℕ) (D : ℝ) (hD : 1 ≤ D) : SelbergSieve where
  toBoundingSieve := sgBoundingSieve x z
  level := D
  one_le_level := hD

end PsiQ2
