import PsiQ2.SophieGermain.Sieve
import PsiQ2.SophieGermain.CRT
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Exact congruence remainder bounds for the Sophie Germain sieve

For a fixed modulus `d`, the integers `n ≤ x` divisible at the polynomial
`n(2n+1)` split into residue classes modulo `d`.  Each successful residue
class has density `1/d` with error at most one point.  Consequently the
congruence sum differs from its expected main term by at most the number of
roots of the polynomial modulo `d`, unconditionally and without any analytic
input.
-/

noncomputable section
namespace PsiQ2

open Finset

theorem sg_dvd_iff_zmod_root (d n : ℕ) [NeZero d] :
    d ∣ n * (2 * n + 1) ↔
      (n : ZMod d) * (2 * (n : ZMod d) + 1) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff (n * (2 * n + 1)) d]
  simp

theorem Icc_one_eq_Ioc_zero (x : ℕ) :
    Finset.Icc 1 x = Finset.Ioc 0 x := by
  ext n
  simp
  omega

/-- A residue class in `x` consecutive integers differs from its mean density
by at most one point. -/
theorem card_residue_Icc_sub_le_one (x d a : ℕ) (hd : 0 < d) :
    |((({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℝ) - (x : ℝ) / d)| ≤ 1 := by
  let A : ℚ := ((x : ℚ) - a) / d
  let B : ℚ := ((0 : ℚ) - a) / d
  let F : ℤ := ⌊A⌋
  let G : ℤ := ⌊B⌋
  have hcardIoc := Nat.Ioc_filter_modEq_card 0 x hd a
  rw [← Icc_one_eq_Ioc_zero x] at hcardIoc
  have harg : B ≤ A := by
    unfold A B
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd
    gcongr
    exact Nat.cast_nonneg x
  have hFGnonneg : 0 ≤ F - G := by
    exact sub_nonneg.mpr (Int.floor_mono harg)
  have hcardz : (({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℤ) = F - G := by
    rw [hcardIoc]
    exact max_eq_left hFGnonneg
  have hcardq : (({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℚ) = (F : ℚ) - G := by
    exact_mod_cast hcardz
  have hAB : A - B = (x : ℚ) / d := by
    unfold A B
    have hdq : (d : ℚ) ≠ 0 := by positivity
    field_simp [hdq]
    ring
  have hFle : (F : ℚ) ≤ A := Int.floor_le A
  have hFlt : A < (F : ℚ) + 1 := Int.lt_floor_add_one A
  have hGle : (G : ℚ) ≤ B := Int.floor_le B
  have hGlt : B < (G : ℚ) + 1 := Int.lt_floor_add_one B
  have hupper : (({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℚ) < (x : ℚ) / d + 1 := by
    rw [hcardq]
    linarith
  have hlower : (x : ℚ) / d - 1 < (({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℚ) := by
    rw [hcardq]
    linarith
  have hupperR : (({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℝ) <
      (x : ℝ) / d + 1 := by
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hupper
    simpa using hcast
  have hlowerR : (x : ℝ) / d - 1 <
      (({n ∈ Finset.Icc 1 x | n ≡ a [MOD d]}).card : ℝ) := by
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hlower
    simpa using hcast
  rw [abs_le]
  constructor <;> linarith


theorem zmod_cast_eq_iff_modEq_val {d : ℕ} [NeZero d] (n : ℕ) (z : ZMod d) :
    (n : ZMod d) = z ↔ n ≡ z.val [MOD d] := by
  rw [← ZMod.natCast_eq_natCast_iff n z.val d, ZMod.natCast_zmod_val]

theorem card_zmodResidue_Icc_sub_le_one (x d : ℕ) [NeZero d] (z : ZMod d) :
    |(((((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z)).card : ℝ) - (x : ℝ) / d)| ≤ 1 := by
  have hfilter :
      ((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z) =
        ((Finset.Icc 1 x).filter fun n : ℕ => n ≡ z.val [MOD d]) := by
    apply Finset.filter_congr
    intro n hn
    exact zmod_cast_eq_iff_modEq_val n z
  rw [hfilter]
  exact card_residue_Icc_sub_le_one x d z.val (NeZero.pos d)


theorem sgFiber_eq_ite (x d : ℕ) [NeZero d] (z : ZMod d) :
    ((((Finset.Icc 1 x).filter fun m : ℕ => d ∣ m * (2 * m + 1))).filter fun n : ℕ => (n : ZMod d) = z) =
      if z * (2 * z + 1) = 0 then
        ((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z)
      else ∅ := by
  by_cases hz : z * (2 * z + 1) = 0
  · simp only [hz, ite_true]
    ext n
    constructor
    · intro hn
      have hn_outer := Finset.mem_filter.mp hn
      have hn_s := Finset.mem_filter.mp hn_outer.1
      exact Finset.mem_filter.mpr ⟨hn_s.1, hn_outer.2⟩
    · intro hn
      have hn_class := Finset.mem_filter.mp hn
      have hrootn : (n : ZMod d) * (2 * (n : ZMod d) + 1) = 0 := by
        rw [hn_class.2]
        exact hz
      have hdiv : d ∣ n * (2 * n + 1) :=
        (sg_dvd_iff_zmod_root d n).mpr hrootn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn_class.1, hdiv⟩, hn_class.2⟩
  · simp only [hz, ite_false]
    ext n
    constructor
    · intro hn
      have hn_outer := Finset.mem_filter.mp hn
      have hn_s := Finset.mem_filter.mp hn_outer.1
      have hrootn := (sg_dvd_iff_zmod_root d n).mp hn_s.2
      rw [hn_outer.2] at hrootn
      exact False.elim (hz hrootn)
    · intro hn
      simp at hn



theorem sgCount_eq_sum_root_residue_cards (x d : ℕ) [NeZero d] :
    (((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod d => z * (2 * z + 1) = 0),
        (((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z).card) := by
  let S : Finset ℕ := (Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)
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
  · simp [hzroot, sgFiber_eq_ite x d z]
  · simp [hzroot, sgFiber_eq_ite x d z]


theorem sgCount_sub_root_mean_abs_le (x d : ℕ) [NeZero d] :
    |(((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ) -
        (x : ℝ) * (sgZModRootCount d : ℝ) / d))| ≤ (sgZModRootCount d : ℝ) := by
  let R : Finset (ZMod d) := Finset.univ.filter fun z : ZMod d => z * (2 * z + 1) = 0
  have hRcard : R.card = sgZModRootCount d := by
    change (sgBadResidues d).card = sgZModRootCount d
    exact (natCard_sgZModRoots_eq_card_sgBadResidues d).symm
  have hcount := sgCount_eq_sum_root_residue_cards x d
  change |(((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ) -
      (x : ℝ) * (sgZModRootCount d : ℝ) / d))| ≤ (sgZModRootCount d : ℝ)
  have hsumreal :
      ((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ)) =
        ∑ z ∈ R, ((((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z).card) : ℝ) := by
    exact_mod_cast hcount
  let mu : ℝ := (x : ℝ) / d
  have hconst : ∑ z ∈ R, mu = (x : ℝ) * (sgZModRootCount d : ℝ) / d := by
    rw [Finset.sum_const, hRcard]
    simp [mu, nsmul_eq_mul]
    ring
  have hmain :
      ((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ)) -
          (x : ℝ) * (sgZModRootCount d : ℝ) / d =
        ∑ z ∈ R, (((((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z).card) : ℝ) - mu) := by
    rw [hsumreal, ← hconst]
    rw [← Finset.sum_sub_distrib]
  calc
    |(((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ) -
        (x : ℝ) * (sgZModRootCount d : ℝ) / d))|
        = |∑ z ∈ R, (((((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z).card) : ℝ) - mu)| := by
          rw [hmain]
    _ ≤ ∑ z ∈ R, |(((((Finset.Icc 1 x).filter fun n : ℕ => (n : ZMod d) = z).card) : ℝ) - mu)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ R, 1 := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact card_zmodResidue_Icc_sub_le_one x d z
    _ = (sgZModRootCount d : ℝ) := by
        simp [hRcard]


/-- The Chinese remainder root count is bounded by `2^ω(d)` for squarefree
`d`: each prime factor contributes at most two roots. -/
theorem sgZModRootCount_le_two_pow_primeFactors_card_of_squarefree
    {d : ℕ} [NeZero d] (hsq : Squarefree d) :
    sgZModRootCount d ≤ 2 ^ d.primeFactors.card := by
  change Nat.card (sgZModRoots d) ≤ 2 ^ d.primeFactors.card
  rw [natCard_sgZModRoots_eq_prod_rootCount_of_squarefree hsq]
  exact prod_sgZModRootCount_primeFactors_le_two_pow_card d

/-- For squarefree `d`, the multiplicative sieve density is the exact root
density modulo `d`. -/
theorem sgNu_eq_rootcount_div_of_squarefree {d : ℕ} [NeZero d]
    (hsq : Squarefree d) :
    sgNu d = (sgZModRootCount d : ℝ) / d := by
  have hnu : ∏ p ∈ d.primeFactors, sgNu p = sgNu d := by
    rw [← sgNu_mult.map_prod_of_subset_primeFactors _ _ subset_rfl,
      Nat.prod_primeFactors_of_squarefree hsq]
  have hrootnat : sgZModRootCount d = ∏ p ∈ d.primeFactors, sgZModRootCount p :=
    natCard_sgZModRoots_eq_prod_rootCount_of_squarefree hsq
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
    _ = (sgZModRootCount d : ℝ) / d := by
      congr 1
      exact_mod_cast hrootnat.symm

/-- The congruence count at a squarefree modulus differs from its sieve main
term by at most `2^ω(d)`. -/
theorem sgCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card
    (x d : ℕ) [NeZero d] (hsq : Squarefree d) :
    |(((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ) -
        (x : ℝ) * sgNu d))| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hbase := sgCount_sub_root_mean_abs_le x d
  have hmean : (x : ℝ) * sgNu d = (x : ℝ) * (sgZModRootCount d : ℝ) / d := by
    rw [sgNu_eq_rootcount_div_of_squarefree hsq]
    ring
  rw [← hmean] at hbase
  have hrootle : (sgZModRootCount d : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast sgZModRootCount_le_two_pow_primeFactors_card_of_squarefree hsq
  exact le_trans hbase hrootle

/-- The remainder term of the Sophie Germain congruence sieve at a divisor of
the sieve modulus is bounded by `2^ω(d)`.  This is the exact pointwise input
needed by the error-sum estimate. -/
theorem sgBoundingSieve_rem_abs_le_two_pow_primeFactors_card
    (x z d : ℕ) (hdvd : d ∣ primorial z) :
    |(sgBoundingSieve x z).rem d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := by
    intro hzero
    subst d
    have hpz : primorial z = 0 := by
      simpa using hdvd
    exact primorial_ne_zero z hpz
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hdvd (squarefree_primorial z)
  have hrem : (sgBoundingSieve x z).rem d =
      ((((Finset.Icc 1 x).filter fun n : ℕ => d ∣ n * (2 * n + 1)).card : ℝ) -
        (x : ℝ) * sgNu d) := by
    rw [BoundingSieve.rem, sgSieve_multSum_eq_card]
    change _ - sgNu d * (x : ℝ) = _ - (x : ℝ) * sgNu d
    ring
  rw [hrem]
  exact @sgCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card x d ⟨hd0⟩ hsq


/-- The Selberg error sum reduces, pointwise and unconditionally, to a weighted
divisor sum with local factor `2^ω(d)`.  No bound for the sieve coefficients
themselves is asserted here. -/
theorem sgBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card
    (x z : ℕ) (w : ℕ → ℝ) :
    (sgBoundingSieve x z).errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d ∈ (primorial z).divisors,
        |(BoundingSieve.lambdaSquared w) d| * (2 : ℝ) ^ d.primeFactors.card := by
  unfold BoundingSieve.errSum
  change (∑ d ∈ (primorial z).divisors,
    |(BoundingSieve.lambdaSquared w) d| * |(sgBoundingSieve x z).rem d|) ≤ _
  refine Finset.sum_le_sum fun d hd => ?_
  have hdvd : d ∣ primorial z := (Nat.mem_divisors.mp hd).1
  exact mul_le_mul_of_nonneg_left
    (sgBoundingSieve_rem_abs_le_two_pow_primeFactors_card x z d hdvd) (abs_nonneg _)

end PsiQ2
