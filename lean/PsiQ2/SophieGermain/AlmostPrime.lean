import PsiQ2.SophieGermain.UpperBound

/-!
# Almost primes and survivors of the Sophie Germain sieve

This file records the elementary structural meaning of surviving the congruence
sieve at a positive power level.  If every prime factor of `m` exceeds `z` and
`m` is below `z^s`, then `m` cannot have `s` or more prime factors counted with
multiplicity.  No lower-bound sieve assertion is involved.
-/

namespace PsiQ2

/-- An almost prime of order `k`: a nonzero integer with at most `k` prime
factors counted with multiplicity. -/
def IsAlmostPrime (k n : ℕ) : Prop :=
  n ≠ 0 ∧ n.primeFactorsList.length ≤ k

/-- Survivors of the Sophie Germain congruence sieve: `n ≤ x` and no prime
`p ≤ z` divides `n(2n+1)`. -/
def sgSurvivor (x z n : ℕ) : Prop :=
  n ≤ x ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ n * (2 * n + 1)

/-- The number of survivors in `1 ≤ n ≤ x`. -/
noncomputable def sgSurvivorCount (x z : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun n => sgSurvivor x z n).card

lemma pow_le_list_prod_of_forall_le (a : ℕ) :
    ∀ L : List ℕ, (∀ q ∈ L, a ≤ q) → a ^ L.length ≤ L.prod := by
  intro L
  induction L with
  | nil => simp
  | cons q qs ih =>
      intro h
      have hq : a ≤ q := h q (by simp)
      have htail : ∀ r ∈ qs, a ≤ r := by
        intro r hr
        exact h r (by simp [hr])
      have hi := ih htail
      calc
        a ^ (q :: qs).length = a ^ qs.length * a := by
          simp [pow_succ]
        _ ≤ qs.prod * q := Nat.mul_le_mul hi hq
        _ = (q :: qs).prod := by simp [List.prod_cons, mul_comm]

lemma z_succ_le_of_primeFactorsList_mem_of_survivor {x z n q : ℕ}
    (hsv : sgSurvivor x z n) (_hn : n ≠ 0) (hq : q ∈ n.primeFactorsList) :
    z + 1 ≤ q := by
  have hpq : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have hqdvdn : q ∣ n := Nat.dvd_of_mem_primeFactorsList hq
  have hqdvdprod : q ∣ n * (2 * n + 1) := dvd_mul_of_dvd_left hqdvdn _
  by_contra hnot
  have hqz : q ≤ z := by omega
  exact hsv.2 q hpq hqz hqdvdprod

lemma z_succ_le_of_primeFactorsList_mem_of_survivor_two_mul_add_one {x z n q : ℕ}
    (hsv : sgSurvivor x z n) (hq : q ∈ (2 * n + 1).primeFactorsList) :
    z + 1 ≤ q := by
  have hpq : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have hqdvdm : q ∣ 2 * n + 1 := Nat.dvd_of_mem_primeFactorsList hq
  have hqdvdprod : q ∣ n * (2 * n + 1) := dvd_mul_of_dvd_right hqdvdm _
  by_contra hnot
  have hqz : q ≤ z := by omega
  exact hsv.2 q hpq hqz hqdvdprod

/-- At sieve level `z` with `x ≤ z^s`, survivors are almost-prime in both
coordinates: `Ω(n) < s` and `Ω(2n+1) ≤ s`.  The second inequality uses
`3 ≤ z`; no additional largeness hypothesis on `x` is needed in this explicit
power formulation. -/
theorem survivor_almostPrime {x z s n : ℕ} (hz : 3 ≤ z) (hs : 1 ≤ s)
    (hzx : x ≤ z ^ s) (hsv : sgSurvivor x z n) :
    n.primeFactorsList.length < s ∧
      (2 * n + 1).primeFactorsList.length ≤ s := by
  constructor
  · by_contra hnot
    have hsle : s ≤ n.primeFactorsList.length := by omega
    by_cases hn0 : n = 0
    · subst n
      simp at hsle
      omega
    · have hall : ∀ q ∈ n.primeFactorsList, z + 1 ≤ q := fun q hq =>
        z_succ_le_of_primeFactorsList_mem_of_survivor hsv hn0 hq
      have hprodlow := pow_le_list_prod_of_forall_le (z + 1) n.primeFactorsList hall
      rw [Nat.prod_primeFactorsList hn0] at hprodlow
      have hpowmono : (z + 1) ^ s ≤ (z + 1) ^ n.primeFactorsList.length :=
        Nat.pow_le_pow_right (by omega : 0 < z + 1) hsle
      have hle : (z + 1) ^ s ≤ z ^ s := by
        calc
          (z + 1) ^ s ≤ (z + 1) ^ n.primeFactorsList.length := hpowmono
          _ ≤ n := hprodlow
          _ ≤ x := hsv.1
          _ ≤ z ^ s := hzx
      have hlt : z ^ s < (z + 1) ^ s :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self z) (by omega : s ≠ 0)
      exact not_le_of_gt hlt hle
  · by_contra hnot
    have hsle : s + 1 ≤ (2 * n + 1).primeFactorsList.length := by omega
    let m : ℕ := 2 * n + 1
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hall : ∀ q ∈ m.primeFactorsList, z + 1 ≤ q := by
      intro q hq
      exact z_succ_le_of_primeFactorsList_mem_of_survivor_two_mul_add_one hsv hq
    have hprodlow := pow_le_list_prod_of_forall_le (z + 1) m.primeFactorsList hall
    rw [Nat.prod_primeFactorsList hm0] at hprodlow
    have hpowmono : (z + 1) ^ (s + 1) ≤ (z + 1) ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega : 0 < z + 1) hsle
    have hlow : (z + 1) ^ (s + 1) ≤ m := hpowmono.trans hprodlow
    have hlinear : 2 * z ^ s + 1 < z ^ (s + 1) := by
      rw [pow_succ, mul_comm]
      have hthree : 3 * z ^ s ≤ z ^ s * z := by
        simpa [mul_comm] using Nat.mul_le_mul_left (z ^ s) hz
      have hone_lt : 1 < z ^ s := by
        exact Nat.one_lt_pow (by omega : s ≠ 0) (by omega : 1 < z)
      omega
    have hupper : m < (z + 1) ^ (s + 1) := by
      calc
        m = 2 * n + 1 := rfl
        _ ≤ 2 * z ^ s + 1 := by
          have hnx : n ≤ z ^ s := hsv.1.trans hzx
          omega
        _ < z ^ (s + 1) := hlinear
        _ < (z + 1) ^ (s + 1) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self z) (by omega : s + 1 ≠ 0)
    exact not_lt_of_ge hlow hupper

/-- Survivorship is exactly coprimality of the sifted polynomial value to the
primorial sieve modulus. -/
theorem sgSurvivor_iff_coprime_primorial {x z n : ℕ} (hnx : n ≤ x) :
    sgSurvivor x z n ↔ Nat.Coprime (primorial z) (n * (2 * n + 1)) := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkdvd hkm
    have hkz : k ≤ z := hk.dvd_primorial_iff.mp hkdvd
    exact h.2 k hk hkz hkm
  · intro hcop
    refine ⟨hnx, ?_⟩
    intro p hp hpz hpdvd
    have hpP : p ∣ primorial z := hp.dvd_primorial_iff.mpr hpz
    have hpgcd : p ∣ Nat.gcd (primorial z) (n * (2 * n + 1)) :=
      Nat.dvd_gcd hpP hpdvd
    rw [hcop] at hpgcd
    exact hp.not_dvd_one hpgcd

/-- The survivor count is exactly the cardinality counted by the sifted sum:
the polynomial-value map is injective, and coprimality to the primorial is the
survivor condition. -/
theorem sgSurvivorCount_eq_card_coprime_support (x z : ℕ) :
    sgSurvivorCount x z =
      ((sgSieveSupport x).filter fun m => Nat.Coprime (primorial z) m).card := by
  classical
  let f : ℕ → ℕ := fun n => n * (2 * n + 1)
  have hfilter_pred :
      ((Finset.Icc 1 x).filter fun n => Nat.Coprime (primorial z) (f n)) =
        ((Finset.Icc 1 x).filter fun n => sgSurvivor x z n) := by
    apply Finset.filter_congr
    intro n hn
    have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
    exact (sgSurvivor_iff_coprime_primorial (x := x) (z := z) (n := n) hnx).symm
  unfold sgSurvivorCount sgSieveSupport
  change (((Finset.Icc 1 x).filter fun n => sgSurvivor x z n).card) =
    ((((Finset.Icc 1 x).image f).filter fun m => Nat.Coprime (primorial z) m).card)
  rw [Finset.filter_image]
  change (((Finset.Icc 1 x).filter fun n => sgSurvivor x z n).card) =
    ((((Finset.Icc 1 x).filter fun n => Nat.Coprime (primorial z) (f n)).image f).card)
  rw [hfilter_pred]
  exact (Finset.card_image_of_injective _ sgSieveMap_strictMono.injective).symm

theorem sgSurvivorCount_cast_eq_siftedSum (x z : ℕ) :
    (sgSurvivorCount x z : ℝ) = (sgBoundingSieve x z).siftedSum := by
  rw [sgSurvivorCount_eq_card_coprime_support x z, sgSiftedSum_eq_card x z]

/-- The finite truncated-optimal Selberg upper bound for the sifted survivor
count itself.  Unlike the prime-counting application, there is no additional
small-prime `z+1` term here. -/
theorem sgSiftedSum_le_truncated_optimal_crude_error (x z R : ℕ) (hR : 1 ≤ R) :
    (sgBoundingSieve x z).siftedSum ≤
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) R +
        (R : ℝ) ^ 8 := by
  let S : BoundingSieve := sgBoundingSieve x z
  let w : ℕ → ℝ := truncatedSelbergOptimalLambda S R
  have hw : w 1 = 1 := truncatedSelbergOptimalLambda_one S hR
  have hsieve := S.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw)
  have hmain := mainSum_truncatedSelbergOptimalLambda S hR
  rw [hmain] at hsieve
  have hmass : S.totalMass * (1 / truncatedSelbergDenominator S R) =
      (x : ℝ) / truncatedSelbergDenominator S R := by
    change (x : ℝ) * (1 / truncatedSelbergDenominator S R) = _
    ring
  rw [hmass] at hsieve
  have herr := sgBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum x z R hR
  have hsum := sum_eight_pow_primeFactors_card_le_cutoff_pow_eight z R hR
  change S.siftedSum ≤ (x : ℝ) / truncatedSelbergDenominator S R +
    S.errSum (BoundingSieve.lambdaSquared w) at hsieve
  have hSerr : S.errSum (BoundingSieve.lambdaSquared w) ≤ (R : ℝ) ^ 8 := by
    change (sgBoundingSieve x z).errSum
      (BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda (sgBoundingSieve x z) R)) ≤ _
    exact herr.trans hsum
  linarith

private theorem survivor_div_le_sixtyfour_of_denominator {x D L : ℝ} (hx : 0 ≤ x)
    (hL : 0 < L) (hDineq : L ^ 2 / 64 ≤ D) :
    x / D ≤ 64 * x / L ^ 2 := by
  have hsmallpos : 0 < L ^ 2 / 64 := by positivity
  have h := div_le_div_of_nonneg_left hx hsmallpos hDineq
  calc
    x / D ≤ x / (L ^ 2 / 64) := h
    _ = 64 * x / L ^ 2 := by
      field_simp [ne_of_gt hL]

private theorem survivor_sixtyfour_ratio_le_sevensevenfourfour {x lr lx : ℝ} (hx : 0 ≤ x)
    (hlx : 0 < lx) (hrel : lx ≤ 11 * lr) :
    64 * x / lr ^ 2 ≤ 7744 * x / lx ^ 2 := by
  have hsmallpos : 0 < (lx / 11) ^ 2 := by positivity
  have hden : (lx / 11) ^ 2 ≤ lr ^ 2 := by
    have h0 : 0 ≤ lx / 11 := by positivity
    have hle : lx / 11 ≤ lr := by nlinarith
    exact pow_le_pow_left₀ h0 hle 2
  have h := div_le_div_of_nonneg_left (show 0 ≤ 64 * x by positivity) hsmallpos hden
  calc
    64 * x / lr ^ 2 ≤ (64 * x) / ((lx / 11) ^ 2) := h
    _ = 7744 * x / lx ^ 2 := by
      field_simp [ne_of_gt hlx]
      ring

private theorem survivor_div_le_121_ratio_of_sq {x R L : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hSq : L ^ 2 ≤ 121 * R) :
    x / R ≤ 121 * x / L ^ 2 := by
  have hsmallpos : 0 < L ^ 2 / 121 := by positivity
  have hden : L ^ 2 / 121 ≤ R := by
    nlinarith
  have h := div_le_div_of_nonneg_left hx hsmallpos hden
  calc
    x / R ≤ x / (L ^ 2 / 121) := h
    _ = 121 * x / L ^ 2 := by
      field_simp [ne_of_gt hL]

/-- The sifted survivor count at the Brief-30 ninth-root dyadic level has the
same unconditional Brun--Selberg order as `piSG`.  The constants are inherited
from the finite Selberg denominator and error estimates. -/
theorem card_survivors_le {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (sgSurvivorCount x (sgNinthDyadic x) : ℝ) ≤
      8000 * (x : ℝ) / (Real.log x) ^ 2 := by
  let R : ℕ := sgNinthDyadic x
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ 99 := by positivity
    omega
  have hL99 : 99 ≤ Nat.log 2 x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk11 : 11 ≤ Nat.log 2 x / 9 := by omega
  have hR256 : 256 ≤ R := by
    have hpow : (2 : ℕ) ^ 11 ≤ 2 ^ (Nat.log 2 x / 9) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hk11
    have hnum : 256 ≤ (2 : ℕ) ^ 11 := by norm_num
    exact hnum.trans hpow
  have hR1 : 1 ≤ R := by omega
  rw [sgSurvivorCount_cast_eq_siftedSum x R]
  have hbase := sgSiftedSum_le_truncated_optimal_crude_error x R R hR1
  have hDlow := truncatedSelbergDenominator_ge_log_sq x R R le_rfl hR256
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hRpos : 0 < (R : ℝ) := by positivity
  have hRgt1 : 1 < (R : ℝ) := by
    have h256real : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR256
    norm_num at h256real ⊢
    linarith
  have hlRpos : 0 < Real.log (R : ℝ) := Real.log_pos hRgt1
  have hxgt1 : 1 < (x : ℝ) := by
    have h2x : (2 : ℝ) ≤ (x : ℝ) := by
      have h2xn : 2 ≤ x := by
        have hpowx : (2 : ℕ) ^ 1 ≤ 2 ^ 99 :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 99)
        have h2pow : 2 ≤ 2 ^ 99 := by simpa using hpowx
        exact h2pow.trans hx
      exact_mod_cast h2xn
    linarith
  have hlxpos : 0 < Real.log x := Real.log_pos hxgt1
  have hmaina :
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R ≤
        64 * (x : ℝ) / (Real.log (R : ℝ)) ^ 2 :=
    survivor_div_le_sixtyfour_of_denominator hxnonneg hlRpos hDlow
  have hlogrel : Real.log x ≤ 11 * Real.log (R : ℝ) :=
    (log_x_lt_eleven_log_sgNinthDyadic hx).le
  have hmainb :
      64 * (x : ℝ) / (Real.log (R : ℝ)) ^ 2 ≤
        7744 * (x : ℝ) / (Real.log x) ^ 2 :=
    survivor_sixtyfour_ratio_le_sevensevenfourfour hxnonneg hlxpos hlogrel
  have hmain :
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R ≤
        7744 * (x : ℝ) / (Real.log x) ^ 2 := hmaina.trans hmainb
  have hSq := sq_log_x_le_121_sgNinthDyadic hx
  change (Real.log x) ^ 2 ≤ 121 * (R : ℝ) at hSq
  have hdivratio :
      (x : ℝ) / (R : ℝ) ≤ 121 * (x : ℝ) / (Real.log x) ^ 2 :=
    survivor_div_le_121_ratio_of_sq hxnonneg hlxpos hSq
  have hpow9nat : R ^ 9 ≤ x := by
    change sgNinthDyadic x ^ 9 ≤ x
    exact sgNinthDyadic_pow9_le hx0
  have hpow9real : (R : ℝ) ^ 9 ≤ (x : ℝ) := by exact_mod_cast hpow9nat
  have hR8mul : (R : ℝ) ^ 8 * (R : ℝ) ≤ (x : ℝ) := by
    simpa [pow_succ] using hpow9real
  have hR8le : (R : ℝ) ^ 8 ≤ (x : ℝ) / (R : ℝ) :=
    (le_div_iff₀ hRpos).mpr hR8mul
  have hR8final : (R : ℝ) ^ 8 ≤ 121 * (x : ℝ) / (Real.log x) ^ 2 :=
    hR8le.trans hdivratio
  rw [mul_div_assoc] at hmain hR8final ⊢
  have hsum : (sgBoundingSieve x R).siftedSum ≤
      (7744 + 121) * ((x : ℝ) / (Real.log x) ^ 2) := by
    nlinarith
  have hQnonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  norm_num at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by norm_num : (7865 : ℝ) ≤ 8000) hQnonneg)

end PsiQ2
