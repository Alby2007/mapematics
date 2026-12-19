import PsiQ2.SophieGermain.AlmostPrime
import Mathlib.Data.Nat.ChineseRemainder

/-!
# The Sophie Germain sieve in one arithmetic progression

For a modulus `ℓ` coprime to the sifted squarefree moduli, the congruence
sieve can be restricted to a progression modulo `ℓ` without changing the
local root density.  The Chinese remainder theorem turns each intersection of
a progression class and a polynomial root class into one class modulo `d·ℓ`.
-/

noncomputable section
namespace PsiQ2

open Finset

/-- Polynomial values attached to integers in one residue class modulo `ℓ`. -/
noncomputable def sgAPSieveSupport (x ℓ a : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ]).image
    fun n => n * (2 * n + 1)

/-- The Sophie Germain congruence sieve restricted to the progression
`n ≡ a (mod ℓ)`.  The real mass is taken as `x/ℓ`; the exact finite remainder
is controlled separately. -/
noncomputable def sgAPBoundingSieve (x z ℓ a : ℕ) : BoundingSieve where
  support := sgAPSieveSupport x ℓ a
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (x : ℝ) / ℓ
  nu := sgNu
  nu_mult := sgNu_mult
  nu_pos_of_prime := fun p hp _ => sgNu_pos_of_prime (p := p) hp
  nu_lt_one_of_prime := fun p hp _ => sgNu_lt_one_of_prime (p := p) hp

theorem sgAPSieve_multSum_eq_card (x z ℓ a d : ℕ) :
    (sgAPBoundingSieve x z ℓ a).multSum d =
      ((((Finset.Icc 1 x).filter fun n =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card) : ℝ) := by
  classical
  simp [BoundingSieve.multSum, sgAPBoundingSieve]
  unfold sgAPSieveSupport
  rw [Finset.filter_image, Finset.card_image_of_injective _ sgSieveMap_strictMono.injective]
  rw [Finset.filter_filter]

/-- If `d` and `ℓ` are coprime, the intersection of a root class modulo `d`
with a fixed progression modulo `ℓ` is one residue class modulo `d·ℓ`. -/
theorem sgAP_zmod_filter_eq_crt_residue (x d ℓ a : ℕ) [NeZero d]
    (hcop : d.Coprime ℓ) (z : ZMod d) :
    ((Finset.Icc 1 x).filter fun n =>
        n ≡ a [MOD ℓ] ∧ (n : ZMod d) = z) =
      ((Finset.Icc 1 x).filter fun n =>
        n ≡ ↑(Nat.chineseRemainder hcop z.val a) [MOD d * ℓ]) := by
  classical
  let c := Nat.chineseRemainder hcop z.val a
  have hcd : (c : ℕ) ≡ z.val [MOD d] := c.prop.1
  have hcl : (c : ℕ) ≡ a [MOD ℓ] := c.prop.2
  ext n
  constructor
  · intro hn
    have hndata := Finset.mem_filter.mp hn
    have hnI := hndata.1
    have hnl : n ≡ a [MOD ℓ] := hndata.2.1
    have hnzcast : (n : ZMod d) = z := hndata.2.2
    have hndz : n ≡ z.val [MOD d] := (zmod_cast_eq_iff_modEq_val n z).mp hnzcast
    have hnCd : n ≡ (c : ℕ) [MOD d] := hndz.trans hcd.symm
    have hnCl : n ≡ (c : ℕ) [MOD ℓ] := hnl.trans hcl.symm
    have hnprod : n ≡ (c : ℕ) [MOD d * ℓ] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hnCd, hnCl⟩
    exact Finset.mem_filter.mpr ⟨hnI, hnprod⟩
  · intro hn
    have hndata := Finset.mem_filter.mp hn
    have hnI := hndata.1
    have hnprod : n ≡ (c : ℕ) [MOD d * ℓ] := hndata.2
    have hpair := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hnprod
    have hndz : n ≡ z.val [MOD d] := hpair.1.trans hcd
    have hnl : n ≡ a [MOD ℓ] := hpair.2.trans hcl
    have hnzcast : (n : ZMod d) = z := (zmod_cast_eq_iff_modEq_val n z).mpr hndz
    exact Finset.mem_filter.mpr ⟨hnI, hnl, hnzcast⟩


/-- Fibers of the restricted congruence count over residue classes modulo `d`.
Only the polynomial roots modulo `d` contribute. -/
theorem sgAPFiber_eq_ite (x d ℓ a : ℕ) [NeZero d] (z : ZMod d) :
    ((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1))).filter fun n : ℕ => (n : ZMod d) = z) =
      if z * (2 * z + 1) = 0 then
        ((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ a [MOD ℓ] ∧ (n : ZMod d) = z)
      else ∅ := by
  classical
  by_cases hz : z * (2 * z + 1) = 0
  · simp only [hz, ite_true]
    ext n
    constructor
    · intro hn
      have hn_outer := Finset.mem_filter.mp hn
      have hn_s := Finset.mem_filter.mp hn_outer.1
      exact Finset.mem_filter.mpr ⟨hn_s.1, hn_s.2.1, hn_outer.2⟩
    · intro hn
      have hn_class := Finset.mem_filter.mp hn
      have hrootn : (n : ZMod d) * (2 * (n : ZMod d) + 1) = 0 := by
        rw [hn_class.2.2]
        exact hz
      have hdiv : d ∣ n * (2 * n + 1) :=
        (sg_dvd_iff_zmod_root d n).mpr hrootn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn_class.1, hn_class.2.1, hdiv⟩, hn_class.2.2⟩
  · simp only [hz, ite_false]
    ext n
    constructor
    · intro hn
      have hn_outer := Finset.mem_filter.mp hn
      have hn_s := Finset.mem_filter.mp hn_outer.1
      have hrootn := (sg_dvd_iff_zmod_root d n).mp hn_s.2.2
      rw [hn_outer.2] at hrootn
      exact False.elim (hz hrootn)
    · intro hn
      simp at hn

/-- The restricted congruence count decomposes as a sum over root residue
classes modulo `d`. -/
theorem sgAPCount_eq_sum_root_residue_cards (x d ℓ a : ℕ) [NeZero d] :
    (((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod d => z * (2 * z + 1) = 0),
        (((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ a [MOD ℓ] ∧ (n : ZMod d) = z).card) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 x).filter fun n : ℕ =>
    n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)
  have hmap : Set.MapsTo (fun n : ℕ => (n : ZMod d)) ↑S ↑(Finset.univ : Finset (ZMod d)) := by
    intro n hn
    simp
  have hdecomp := Finset.card_eq_sum_card_fiberwise (s := S)
    (f := fun n : ℕ => (n : ZMod d)) (t := Finset.univ) hmap
  change S.card = _
  rw [hdecomp]
  dsimp [S]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  by_cases hzroot : z * (2 * z + 1) = 0
  · simp [hzroot, sgAPFiber_eq_ite x d ℓ a z]
  · simp [hzroot, sgAPFiber_eq_ite x d ℓ a z]

/-- After the Chinese remainder reduction, the restricted congruence count is
a sum of counts of single residue classes modulo `d·ℓ`. -/
theorem sgAPCount_eq_sum_crt_residue_cards (x d ℓ a : ℕ) [NeZero d]
    (hcop : d.Coprime ℓ) :
    (((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod d => z * (2 * z + 1) = 0),
        (((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ ↑(Nat.chineseRemainder hcop z.val a) [MOD d * ℓ]).card) := by
  classical
  rw [sgAPCount_eq_sum_root_residue_cards x d ℓ a]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [sgAP_zmod_filter_eq_crt_residue x d ℓ a hcop z]



/-- The restricted congruence count differs from the exact Chinese remainder
mean by at most the number of polynomial roots modulo `d`. -/
theorem sgAPCount_sub_root_mean_abs_le (x d ℓ a : ℕ) [NeZero d] [NeZero ℓ]
    (hcop : d.Coprime ℓ) :
    |(((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card : ℝ) -
        (x : ℝ) * (sgZModRootCount d : ℝ) / (d * ℓ)))| ≤
      (sgZModRootCount d : ℝ) := by
  classical
  let R : Finset (ZMod d) := Finset.univ.filter fun z : ZMod d => z * (2 * z + 1) = 0
  have hRcard : R.card = sgZModRootCount d := by
    change (sgBadResidues d).card = sgZModRootCount d
    exact (natCard_sgZModRoots_eq_card_sgBadResidues d).symm
  have hcount := sgAPCount_eq_sum_crt_residue_cards x d ℓ a hcop
  have hsumreal :
      ((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card : ℝ)) =
        ∑ z ∈ R, ((((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ ↑(Nat.chineseRemainder hcop z.val a) [MOD d * ℓ]).card) : ℝ) := by
    exact_mod_cast hcount
  let mu : ℝ := (x : ℝ) / (d * ℓ)
  have hconst : ∑ z ∈ R, mu = (x : ℝ) * (sgZModRootCount d : ℝ) / (d * ℓ) := by
    rw [Finset.sum_const, hRcard]
    simp [mu, nsmul_eq_mul]
    ring
  have hmain :
      ((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card : ℝ)) -
          (x : ℝ) * (sgZModRootCount d : ℝ) / (d * ℓ) =
        ∑ z ∈ R, (((((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ ↑(Nat.chineseRemainder hcop z.val a) [MOD d * ℓ]).card) : ℝ) - mu) := by
    rw [hsumreal, ← hconst]
    rw [← Finset.sum_sub_distrib]
  have hdlpos : 0 < d * ℓ := mul_pos (NeZero.pos d) (NeZero.pos ℓ)
  calc
    |(((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card : ℝ) -
        (x : ℝ) * (sgZModRootCount d : ℝ) / (d * ℓ)))|
        = |∑ z ∈ R, (((((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ ↑(Nat.chineseRemainder hcop z.val a) [MOD d * ℓ]).card) : ℝ) - mu)| := by
          rw [hmain]
    _ ≤ ∑ z ∈ R, |((((Finset.Icc 1 x).filter fun n : ℕ =>
          n ≡ ↑(Nat.chineseRemainder hcop z.val a) [MOD d * ℓ]).card) : ℝ) - mu| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ R, 1 := by
        refine Finset.sum_le_sum fun z hz => ?_
        simpa [mu] using card_residue_Icc_sub_le_one x (d * ℓ)
          ↑(Nat.chineseRemainder hcop z.val a) hdlpos
    _ = (sgZModRootCount d : ℝ) := by
        simp [hRcard]

/-- For squarefree `d` coprime to the progression modulus, the restricted
congruence remainder about the sieve mean is bounded by `2^ω(d)`. -/
theorem sgAPCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card
    (x d ℓ a : ℕ) [NeZero d] [NeZero ℓ]
    (hcop : d.Coprime ℓ) (hsq : Squarefree d) :
    |(((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card : ℝ) -
        ((x : ℝ) / ℓ) * sgNu d))| ≤
      (2 : ℝ) ^ d.primeFactors.card := by
  have hbase := sgAPCount_sub_root_mean_abs_le x d ℓ a hcop
  have hmean : (x : ℝ) * (sgZModRootCount d : ℝ) / (d * ℓ) =
      ((x : ℝ) / ℓ) * sgNu d := by
    rw [sgNu_eq_rootcount_div_of_squarefree hsq]
    ring
  rw [hmean] at hbase
  have hrootle : (sgZModRootCount d : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast sgZModRootCount_le_two_pow_primeFactors_card_of_squarefree hsq
  exact hbase.trans hrootle



/-- If `ℓ` is a prime larger than the sieve height, every divisor of the
primorial sieve modulus is coprime to `ℓ`. -/
theorem coprime_of_dvd_primorial_of_prime_lt {d z ℓ : ℕ}
    (hdvd : d ∣ primorial z) (hℓ : ℓ.Prime) (hzℓ : z < ℓ) :
    d.Coprime ℓ := by
  have hnot : ¬ ℓ ∣ d := by
    intro hld
    have hlP : ℓ ∣ primorial z := hld.trans hdvd
    have hle : ℓ ≤ z := hℓ.dvd_primorial_iff.mp hlP
    omega
  exact (hℓ.coprime_iff_not_dvd.mpr hnot).symm

/-- The remainder of the arithmetic-progression sieve at a divisor of the
sieve modulus is bounded by `2^ω(d)`, exactly as in the unrestricted sieve. -/
theorem sgAPBoundingSieve_rem_abs_le_two_pow_primeFactors_card
    (x z ℓ a d : ℕ) (hdvd : d ∣ primorial z)
    (hℓ : ℓ.Prime) (hzℓ : z < ℓ) :
    |(sgAPBoundingSieve x z ℓ a).rem d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hdvd
  letI : NeZero d := ⟨hd0⟩
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hdvd (squarefree_primorial z)
  have hcop : d.Coprime ℓ := coprime_of_dvd_primorial_of_prime_lt hdvd hℓ hzℓ
  have hrem : (sgAPBoundingSieve x z ℓ a).rem d =
      ((((Finset.Icc 1 x).filter fun n : ℕ =>
        n ≡ a [MOD ℓ] ∧ d ∣ n * (2 * n + 1)).card : ℝ) -
        ((x : ℝ) / ℓ) * sgNu d) := by
    rw [BoundingSieve.rem, sgAPSieve_multSum_eq_card]
    change _ - sgNu d * ((x : ℝ) / ℓ) = _ - ((x : ℝ) / ℓ) * sgNu d
    ring
  rw [hrem]
  exact sgAPCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card x d ℓ a hcop hsq

/-- The Selberg error sum of the arithmetic-progression sieve reduces to the
same weighted divisor sum as in the unrestricted sieve. -/
theorem sgAPBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card
    (x z ℓ a : ℕ) (hℓ : ℓ.Prime) (hzℓ : z < ℓ) (w : ℕ → ℝ) :
    (sgAPBoundingSieve x z ℓ a).errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d ∈ (primorial z).divisors,
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := by
  unfold BoundingSieve.errSum
  change (∑ d ∈ (primorial z).divisors,
    |(BoundingSieve.lambdaSquared w) d| * |(sgAPBoundingSieve x z ℓ a).rem d|) ≤ _
  refine Finset.sum_le_sum fun d hd => ?_
  have hdvd : d ∣ primorial z := (Nat.mem_divisors.mp hd).1
  exact mul_le_mul_of_nonneg_left
    (sgAPBoundingSieve_rem_abs_le_two_pow_primeFactors_card x z ℓ a d hdvd hℓ hzℓ)
    (abs_nonneg _)



/-- The truncated-optimal error sum in the progression sieve has the same
finite `8^ω(d)` divisor bound as the unrestricted sieve. -/
theorem sgAPBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum
    (x z ℓ a R : ℕ) (hR : 1 ≤ R) (hℓ : ℓ.Prime) (hzℓ : z < ℓ) :
    (sgAPBoundingSieve x z ℓ a).errSum
        (BoundingSieve.lambdaSquared
          (truncatedSelbergOptimalLambda (sgAPBoundingSieve x z ℓ a) R)) ≤
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (8 : ℝ) ^ d.primeFactors.card := by
  let S : BoundingSieve := sgAPBoundingSieve x z ℓ a
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hwabs : ∀ d, |w d| ≤ 1 := fun d =>
    abs_truncatedSelbergOptimalLambda_le_one S hR (d := d)
  have hstart := sgAPBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card x z ℓ a hℓ hzℓ w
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
  have hpoint :
      (∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card) ≤
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
        (8 : ℝ) ^ d.primeFactors.card := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdP : d ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hsq : Squarefree d :=
      Squarefree.squarefree_of_dvd hdP (squarefree_primorial z)
    have hcoeff := abs_lambdaSquared_le_four_pow_primeFactors_card_of_squarefree w hwabs hsq
    calc
      |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card
        ≤ (4 : ℝ) ^ d.primeFactors.card * (2 : ℝ) ^ d.primeFactors.card :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (8 : ℝ) ^ d.primeFactors.card := by
          rw [← mul_pow]
          norm_num
  calc
    (sgAPBoundingSieve x z ℓ a).errSum (BoundingSieve.lambdaSquared w) ≤
        ∑ d ∈ (primorial z).divisors,
          |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := hstart
    _ = ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
          |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := hfiltereq
    _ ≤ ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R ^ 2),
          (8 : ℝ) ^ d.primeFactors.card := hpoint

/-- The exact finite truncated-optimal Selberg upper bound for the sifted
survivors in the arithmetic progression. -/
theorem sgAPSiftedSum_le_truncated_optimal_crude_error
    (x z ℓ a R : ℕ) (hR : 1 ≤ R) (hℓ : ℓ.Prime) (hzℓ : z < ℓ) :
    (sgAPBoundingSieve x z ℓ a).siftedSum ≤
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator (sgAPBoundingSieve x z ℓ a) R +
        (R : ℝ) ^ 8 := by
  let S : BoundingSieve := sgAPBoundingSieve x z ℓ a
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hw : w 1 = 1 := truncatedSelbergOptimalLambda_one S hR
  have hsieve := S.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw)
  have hmain := mainSum_truncatedSelbergOptimalLambda S hR
  rw [hmain] at hsieve
  have hmass : S.totalMass * (1 / truncatedSelbergDenominator S R) =
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator S R := by
    change ((x : ℝ) / ℓ) * (1 / truncatedSelbergDenominator S R) = _
    ring
  rw [hmass] at hsieve
  have herr := sgAPBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum x z ℓ a R hR hℓ hzℓ
  have hsum := sum_eight_pow_primeFactors_card_le_cutoff_pow_eight z R hR
  change S.siftedSum ≤ ((x : ℝ) / ℓ) / truncatedSelbergDenominator S R +
    S.errSum (BoundingSieve.lambdaSquared w) at hsieve
  have hSerr : S.errSum (BoundingSieve.lambdaSquared w) ≤ (R : ℝ) ^ 8 := by
    change (sgAPBoundingSieve x z ℓ a).errSum
      (BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda (sgAPBoundingSieve x z ℓ a) R)) ≤ _
    exact herr.trans hsum
  linarith


/-- The Selberg denominator of the progression sieve is literally the same as
that of the unrestricted Sophie Germain sieve: the progression changes only the
support and total mass, not the sieve modulus or density function. -/
theorem truncatedSelbergDenominator_sgAPBoundingSieve_eq
    (x z ℓ a R : ℕ) :
    truncatedSelbergDenominator (sgAPBoundingSieve x z ℓ a) R =
      truncatedSelbergDenominator (sgBoundingSieve x z) R := rfl

/-- The canonical residue class modulo an odd prime `ℓ` for which the companion
`2n+1` is divisible by `ℓ`. -/
def sgCompanionResidue (ℓ : ℕ) : ℕ := (ℓ - 1) / 2

/-- For odd prime `ℓ`, the congruence `n ≡ (ℓ-1)/2 mod ℓ` is exactly the
integrality condition `ℓ ∣ 2n+1`. -/
theorem modEq_sgCompanionResidue_iff_dvd_two_mul_add_one
    (ℓ n : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    n ≡ sgCompanionResidue ℓ [MOD ℓ] ↔ ℓ ∣ 2 * n + 1 := by
  let a : ℕ := sgCompanionResidue ℓ
  have hodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
  have haeq : 2 * a + 1 = ℓ := by
    dsimp [a, sgCompanionResidue]
    rcases hodd with ⟨k, rfl⟩
    omega
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  change n ≡ a [MOD ℓ] ↔ ℓ ∣ 2 * n + 1
  rw [← ZMod.natCast_eq_natCast_iff n a ℓ]
  rw [← ZMod.natCast_eq_zero_iff (2 * n + 1) ℓ]
  norm_num
  change (n : ZMod ℓ) = a ↔ (2 : ZMod ℓ) * n + 1 = 0
  have hazero : (2 : ZMod ℓ) * a + 1 = 0 := by
    have hcast : ((2 * a + 1 : ℕ) : ZMod ℓ) = 0 := by
      rw [haeq]
      simp
    norm_num at hcast ⊢
    exact hcast
  constructor
  · intro hna
    rw [hna, hazero]
  · intro hnzero
    have hlin : (2 : ZMod ℓ) * ((n : ZMod ℓ) - a) = 0 := by
      calc
        (2 : ZMod ℓ) * ((n : ZMod ℓ) - a) =
            ((2 : ZMod ℓ) * n + 1) - ((2 : ZMod ℓ) * a + 1) := by ring
        _ = 0 := by rw [hnzero, hazero]; simp
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      change ((2 : ℕ) : ZMod ℓ) ≠ 0
      intro hz
      have h2dvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hz
      exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2dvd)
    rcases mul_eq_zero.mp hlin with h2z | hdiff
    · exact False.elim (h2ne h2z)
    · exact sub_eq_zero.mp hdiff

/-- The number of sifted survivors lying in a prescribed congruence class. -/
noncomputable def sgAPSurvivorCount (x z ℓ a : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun n =>
    n ≡ a [MOD ℓ] ∧ sgSurvivor x z n).card

/-- The progression survivor count is the cardinality of the coprime part of
the progression sieve support. -/
theorem sgAPSurvivorCount_eq_card_coprime_support (x z ℓ a : ℕ) :
    sgAPSurvivorCount x z ℓ a =
      ((sgAPSieveSupport x ℓ a).filter fun m =>
        Nat.Coprime (primorial z) m).card := by
  classical
  let f : ℕ → ℕ := fun n => n * (2 * n + 1)
  have hfilter_pred :
      ((Finset.Icc 1 x).filter fun n =>
          n ≡ a [MOD ℓ] ∧ Nat.Coprime (primorial z) (f n)) =
        ((Finset.Icc 1 x).filter fun n =>
          n ≡ a [MOD ℓ] ∧ sgSurvivor x z n) := by
    apply Finset.filter_congr
    intro n hn
    have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
    exact and_congr Iff.rfl
      (sgSurvivor_iff_coprime_primorial (x := x) (z := z) (n := n) hnx).symm
  unfold sgAPSurvivorCount sgAPSieveSupport
  change (((Finset.Icc 1 x).filter fun n =>
      n ≡ a [MOD ℓ] ∧ sgSurvivor x z n).card) =
    ((((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ]).image f).filter fun m =>
      Nat.Coprime (primorial z) m).card
  rw [Finset.filter_image]
  change (((Finset.Icc 1 x).filter fun n =>
      n ≡ a [MOD ℓ] ∧ sgSurvivor x z n).card) =
    ((((Finset.Icc 1 x).filter fun n => n ≡ a [MOD ℓ]).filter fun n =>
      Nat.Coprime (primorial z) (f n)).image f).card
  rw [Finset.filter_filter]
  rw [hfilter_pred]
  exact (Finset.card_image_of_injective _ sgSieveMap_strictMono.injective).symm

/-- The sifted sum of the progression sieve is the cardinality of the coprime
part of its support. -/
theorem sgAPSiftedSum_eq_card (x z ℓ a : ℕ) :
    (sgAPBoundingSieve x z ℓ a).siftedSum =
      (((sgAPSieveSupport x ℓ a).filter fun m =>
        Nat.Coprime (primorial z) m).card : ℝ) := by
  simp [BoundingSieve.siftedSum, sgAPBoundingSieve]
  exact Finset.sum_boole (fun m => Nat.Coprime (primorial z) m)
    (sgAPSieveSupport x ℓ a)

theorem sgAPSurvivorCount_cast_eq_siftedSum (x z ℓ a : ℕ) :
    (sgAPSurvivorCount x z ℓ a : ℝ) =
      (sgAPBoundingSieve x z ℓ a).siftedSum := by
  rw [sgAPSurvivorCount_eq_card_coprime_support x z ℓ a,
    sgAPSiftedSum_eq_card x z ℓ a]

/-- Primes `n ≤ x` whose companion is divisible by `ℓ` and whose polynomial
value survives the sieve of height `z`. -/
noncomputable def piSGAP (x z ℓ : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ ℓ ∣ 2 * n + 1 ∧ sgSurvivor x z n).card

/-- Apart from the initial primes up to `z`, the prime progression count is
controlled by the progression survivor count. -/
theorem piSGAP_le_add_one_add_APsurvivorCount
    (x z ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    piSGAP x z ℓ ≤ z + 1 + sgAPSurvivorCount x z ℓ (sgCompanionResidue ℓ) := by
  classical
  let a : ℕ := sgCompanionResidue ℓ
  let S : Finset ℕ := (Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ ℓ ∣ 2 * n + 1 ∧ sgSurvivor x z n
  let A : Finset ℕ := S.filter fun n => z < n
  let B : Finset ℕ := (Finset.Icc 1 x).filter fun n =>
    n ≡ a [MOD ℓ] ∧ sgSurvivor x z n
  have hA_subset : A ⊆ B := by
    intro n hn
    have hnA := Finset.mem_filter.mp hn
    have hnS := Finset.mem_filter.mp hnA.1
    have hnIcc := Finset.mem_Icc.mp hnS.1
    have hp : n.Prime := hnS.2.1
    have hldvd : ℓ ∣ 2 * n + 1 := hnS.2.2.1
    have hsurv : sgSurvivor x z n := hnS.2.2.2
    have hnz : z < n := hnA.2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨hp.one_le, hnIcc.2⟩
    · constructor
      · exact (modEq_sgCompanionResidue_iff_dvd_two_mul_add_one ℓ n hℓ hℓ2).mpr hldvd
      · exact hsurv
  have hA_le_B : A.card ≤ B.card := Finset.card_le_card hA_subset
  have hS_subset : S ⊆ (Finset.Icc 0 z) ∪ A := by
    intro n hn
    have hnS := Finset.mem_filter.mp hn
    by_cases hzn : z < n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hzn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le n, by omega⟩)
  change piSGAP x z ℓ ≤ z + 1 +
    (((Finset.Icc 1 x).filter fun n =>
      n ≡ sgCompanionResidue ℓ [MOD ℓ] ∧ sgSurvivor x z n).card)
  change S.card ≤ z + 1 + B.card
  calc
    S.card ≤ ((Finset.Icc 0 z) ∪ A).card := Finset.card_le_card hS_subset
    _ ≤ (Finset.Icc 0 z).card + A.card := Finset.card_union_le _ _
    _ = (z + 1) + A.card := by
      rw [Nat.card_Icc]
      omega
    _ ≤ (z + 1) + B.card := Nat.add_le_add_left hA_le_B _

/-- The truncated Selberg upper bound for primes in the residue class where
`ℓ` divides the companion. -/
theorem piSG_AP_le (x z R ℓ : ℕ)
    (hR : 1 ≤ R) (hℓ : ℓ.Prime) (hzℓ : z < ℓ) (hℓ2 : ℓ ≠ 2) :
    (piSGAP x z ℓ : ℝ) ≤
      (z + 1 : ℝ) +
        (((x : ℝ) / ℓ + 1) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) +
        (R : ℝ) ^ 8 := by
  let a : ℕ := sgCompanionResidue ℓ
  have hnat := piSGAP_le_add_one_add_APsurvivorCount x z ℓ hℓ hℓ2
  have hreal : (piSGAP x z ℓ : ℝ) ≤
      (z + 1 : ℝ) + (sgAPSurvivorCount x z ℓ a : ℝ) := by
    exact_mod_cast hnat
  rw [sgAPSurvivorCount_cast_eq_siftedSum x z ℓ a] at hreal
  have hsift := sgAPSiftedSum_le_truncated_optimal_crude_error x z ℓ a R hR hℓ hzℓ
  rw [truncatedSelbergDenominator_sgAPBoundingSieve_eq x z ℓ a R] at hsift
  have hDpos : 0 < truncatedSelbergDenominator (sgBoundingSieve x z) R :=
    truncatedSelbergDenominator_pos (sgBoundingSieve x z) hR
  have hnum : (x : ℝ) / ℓ ≤ (x : ℝ) / ℓ + 1 := by linarith
  have hmain :
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator (sgBoundingSieve x z) R ≤
        ((x : ℝ) / ℓ + 1) / truncatedSelbergDenominator (sgBoundingSieve x z) R :=
    div_le_div_of_nonneg_right hnum hDpos.le
  linarith


end PsiQ2
