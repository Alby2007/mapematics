import PsiQ2.SophieGermain.OptimalBound
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Lower bounds for the truncated Sophie Germain Selberg denominator

This file proves the elementary divisor-sum lower bound for the finite Selberg
denominator.  No Mertens estimate is used: the Selberg local factors are first
expanded into prime-power sums, grouped by squarefree radicals, and then bounded
below by the odd divisor hyperbola.
-/

noncomputable section
namespace PsiQ2

/-- The completely multiplicative extension of the Sophie Germain local density
to prime powers.  On squarefree integers it agrees with `sgNu`. -/
noncomputable def sgH : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k => (sgNu p) ^ k
  map_zero' := by simp

theorem sgH_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    sgH n = n.factorization.prod fun p k => (sgNu p) ^ k := by
  simp [sgH, hn]

theorem sgH_one : sgH 1 = 1 := by
  rw [sgH_apply_of_ne_zero one_ne_zero, Nat.factorization_one]
  rfl

theorem sgH_mul_of_ne_zero {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    sgH (m * n) = sgH m * sgH n := by
  rw [sgH_apply_of_ne_zero (mul_ne_zero hm hn), sgH_apply_of_ne_zero hm,
    sgH_apply_of_ne_zero hn, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index
    (fun a _ => pow_zero (sgNu a))
    (fun a _ b₁ b₂ => pow_add (sgNu a) b₁ b₂)

theorem sgH_isMultiplicative : sgH.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨sgH_one, fun hm hn _hmn => sgH_mul_of_ne_zero hm hn⟩

theorem sgH_prime_pow {p k : ℕ} (hp : p.Prime) :
    sgH (p ^ k) = (sgNu p) ^ k := by
  rw [sgH_apply_of_ne_zero (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero (sgNu p))

theorem sgH_nonneg (n : ℕ) : 0 ≤ sgH n := by
  by_cases hn : n = 0
  · simp [sgH, hn]
  rw [sgH_apply_of_ne_zero hn]
  rw [Finsupp.prod]
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := by
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  exact pow_nonneg (le_of_lt (sgNu_pos_of_prime hpp)) _



/-- Divisors of `d^M` whose radical is exactly the squarefree kernel `d`;
the sum of `sgH` over this block. -/
noncomputable def sgRadPowerSum (M : ℕ) : ArithmeticFunction ℝ where
  toFun d := ∑ m ∈ (d ^ M).divisors.filter (fun m => d ∣ m), sgH m
  map_zero' := by
    apply Finset.sum_eq_zero
    intro m hm
    exfalso
    have hmzero : m = 0 := Nat.eq_zero_of_zero_dvd (Finset.mem_filter.mp hm).2
    have hmpos : 0 < m := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
    omega

theorem sgRadPowerSum_apply (M d : ℕ) :
    sgRadPowerSum M d = ∑ m ∈ (d ^ M).divisors.filter (fun m => d ∣ m), sgH m := rfl

theorem sgRadPowerSum_one (M : ℕ) : sgRadPowerSum M 1 = 1 := by
  rw [sgRadPowerSum_apply]
  simp [sgH_one]



theorem sg_dvd_mul_of_coprime_pow_iff {a b u v M : ℕ}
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



theorem sgRadPowerSum_mul_of_coprime (M : ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    sgRadPowerSum M (a * b) = sgRadPowerSum M a * sgRadPowerSum M b := by
  let A : Finset ℕ := (a ^ M).divisors
  let B : Finset ℕ := (b ^ M).divisors
  have hcop : (a ^ M).Coprime (b ^ M) := hab.pow M M
  rw [sgRadPowerSum_apply, sgRadPowerSum_apply, sgRadPowerSum_apply]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [mul_pow, hcop.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (A ×ˢ B).attach, if a * b ∣ x.1.1 * x.1.2 then sgH (x.1.1 * x.1.2) else 0) =
    (∑ u ∈ A, if a ∣ u then sgH u else 0) * (∑ v ∈ B, if b ∣ v then sgH v else 0)
  rw [Finset.sum_attach (A ×ˢ B)
    (fun x : ℕ × ℕ => if a * b ∣ x.1 * x.2 then sgH (x.1 * x.2) else 0)]
  trans ∑ x ∈ A ×ˢ B,
    (if a ∣ x.1 then sgH x.1 else 0) * (if b ∣ x.2 then sgH x.2 else 0)
  · refine Finset.sum_congr rfl fun x hx => ?_
    have huA : x.1 ∈ A := (Finset.mem_product.mp hx).1
    have hvB : x.2 ∈ B := (Finset.mem_product.mp hx).2
    have hu0 : x.1 ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors huA)
    have hv0 : x.2 ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hvB)
    have hudvd : x.1 ∣ a ^ M := (Nat.mem_divisors.mp huA).1
    have hvdvd : x.2 ∣ b ^ M := (Nat.mem_divisors.mp hvB).1
    have hdvdiff := sg_dvd_mul_of_coprime_pow_iff hab hudvd hvdvd
    have hh : sgH (x.1 * x.2) = sgH x.1 * sgH x.2 :=
      sgH_mul_of_ne_zero hu0 hv0
    by_cases hau : a ∣ x.1 <;> by_cases hbv : b ∣ x.2 <;>
      simp [hdvdiff, hau, hbv, hh]
  · rw [Finset.sum_product]
    exact (Finset.sum_mul_sum A B
      (fun u => if a ∣ u then sgH u else 0)
      (fun v => if b ∣ v then sgH v else 0)).symm



theorem sgRadPowerSum_isMultiplicative (M : ℕ) :
    (sgRadPowerSum M).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨sgRadPowerSum_one M,
    fun hm hn hmn => sgRadPowerSum_mul_of_coprime M hm hn hmn⟩

theorem sgRadPowerSum_eq_prod_primeFactors (M : ℕ) {d : ℕ} (hsq : Squarefree d) :
    sgRadPowerSum M d = ∏ p ∈ d.primeFactors, sgRadPowerSum M p := by
  exact ((sgRadPowerSum_isMultiplicative M).prod_primeFactors hsq).symm

theorem sgRadPowerSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    sgRadPowerSum M p = ∑ k ∈ Finset.range M, (sgNu p) ^ (k + 1) := by
  rw [sgRadPowerSum_apply, Finset.sum_filter]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ']
  have h0 : (if p ∣ p ^ 0 then sgH (p ^ 0) else 0) = 0 := by
    rw [pow_zero]
    exact ite_eq_right hp.not_dvd_one
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  rw [ite_eq_left hdvd, sgH_prime_pow hp]



theorem sgRadPowerSum_nonneg (M d : ℕ) : 0 ≤ sgRadPowerSum M d := by
  rw [sgRadPowerSum_apply]
  exact Finset.sum_nonneg fun m hm => sgH_nonneg m

theorem sum_sgNu_pow_succ_le_div_one_sub (M : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.range M, (sgNu p) ^ (k + 1)) ≤ sgNu p / (1 - sgNu p) := by
  have hnonneg : 0 ≤ sgNu p := le_of_lt (sgNu_pos_of_prime hp)
  have hlt : sgNu p < 1 := sgNu_lt_one_of_prime hp
  have hgeo : (∑ k ∈ Finset.Ico 1 (M + 1), (sgNu p) ^ k) ≤
      (sgNu p) ^ 1 / (1 - sgNu p) :=
    geom_sum_Ico_le_of_lt_one hnonneg hlt
  rw [Finset.sum_Ico_eq_sum_range] at hgeo
  simpa [pow_one, add_comm] using hgeo



theorem sgBoundingSieve_selbergTerms_eq_prod {x z d : ℕ}
    (hd : d ∣ primorial z) :
    (sgBoundingSieve x z).selbergTerms d =
      ∏ p ∈ d.primeFactors, sgNu p / (1 - sgNu p) := by
  have hnu : ∏ p ∈ d.primeFactors, sgNu p = sgNu d :=
    (sgBoundingSieve x z).prod_primeFactors_nu hd
  rw [BoundingSieve.selbergTerms_apply (s := sgBoundingSieve x z) d]
  change sgNu d * ∏ p ∈ d.primeFactors, (1 - sgNu p)⁻¹ =
    ∏ p ∈ d.primeFactors, sgNu p / (1 - sgNu p)
  rw [← hnu, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [div_eq_mul_inv]

theorem sgRadPowerSum_le_sgSelbergTerms (M x z : ℕ) {d : ℕ}
    (hd : d ∣ primorial z) :
    sgRadPowerSum M d ≤ (sgBoundingSieve x z).selbergTerms d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (squarefree_primorial z)
  rw [sgRadPowerSum_eq_prod_primeFactors M hsq,
    sgBoundingSieve_selbergTerms_eq_prod hd]
  refine Finset.prod_le_prod₀ (fun p hp => sgRadPowerSum_nonneg M p) fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [sgRadPowerSum_prime M hpp]
  exact sum_sgNu_pow_succ_le_div_one_sub M hpp



/-- Step 2 of the denominator estimate, in the nomenclature of the brief:
the finite radical expansion is bounded by the Selberg terms. -/
theorem selbergTerms_ge_sum_rad (M x z : ℕ) {d : ℕ}
    (hd : d ∣ primorial z) :
    sgRadPowerSum M d ≤ (sgBoundingSieve x z).selbergTerms d :=
  sgRadPowerSum_le_sgSelbergTerms M x z hd


/-- The squarefree radical of a natural number. -/
def sgRad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem sgRad_squarefree (n : ℕ) : Squarefree (sgRad n) :=
  Nat.squarefree_prod_primeFactors n

theorem sgRad_dvd (n : ℕ) : sgRad n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem sgRad_primeFactors (n : ℕ) : (sgRad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

theorem sgRad_pos (n : ℕ) : 0 < sgRad n := by
  unfold sgRad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem sgRad_eq_self_of_squarefree {n : ℕ} (hsq : Squarefree n) : sgRad n = n :=
  Nat.prod_primeFactors_of_squarefree hsq

theorem sgRad_le_of_pos {n : ℕ} (hn : 0 < n) : sgRad n ≤ n :=
  Nat.le_of_dvd hn (sgRad_dvd n)



theorem sgRad_eq_of_mem_powerBlock {d m M : ℕ} (hM : M ≠ 0) (hd0 : d ≠ 0)
    (hsq : Squarefree d)
    (hm : m ∈ (d ^ M).divisors.filter (fun n => d ∣ n)) :
    sgRad m = d := by
  have hmdiv : m ∣ d ^ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
  have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
  have hmpos : 0 < m := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
  have hm0 : m ≠ 0 := ne_of_gt hmpos
  have hdsub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdm hm0
  have hmsub0 : m.primeFactors ⊆ (d ^ M).primeFactors :=
    Nat.primeFactors_mono hmdiv (pow_ne_zero M hd0)
  have hmsub : m.primeFactors ⊆ d.primeFactors := by
    rw [Nat.primeFactors_pow d hM] at hmsub0
    exact hmsub0
  have hpfeq : m.primeFactors = d.primeFactors :=
    Finset.Subset.antisymm hmsub hdsub
  calc
    sgRad m = ∏ p ∈ m.primeFactors, p := rfl
    _ = ∏ p ∈ d.primeFactors, p := by rw [hpfeq]
    _ = d := Nat.prod_primeFactors_of_squarefree hsq



theorem mem_powerBlock_sgRad {n R : ℕ} (hnpos : 0 < n) (hnR : n ≤ R) :
    n ∈ (sgRad n ^ R).divisors.filter (fun m => sgRad n ∣ m) := by
  have hn0 : n ≠ 0 := ne_of_gt hnpos
  have hrad0 : sgRad n ≠ 0 := ne_of_gt (sgRad_pos n)
  have hn_dvd_rad_pow_self : n ∣ sgRad n ^ n := by
    simpa [sgRad] using Nat.dvd_prod_primeFactors_pow_self hn0
  have hpowle : sgRad n ^ n ∣ sgRad n ^ R := Nat.pow_dvd_pow _ hnR
  refine Finset.mem_filter.mpr ⟨?_, sgRad_dvd n⟩
  exact Nat.mem_divisors.mpr
    ⟨hn_dvd_rad_pow_self.trans hpowle, pow_ne_zero R hrad0⟩



/-- Positive squarefree integers up to `R`. -/
def sgSquarefreeUpto (R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter fun d => Squarefree d

theorem disjoint_powerBlock_of_ne {d e M : ℕ} (hM : M ≠ 0)
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hsqd : Squarefree d) (hsqe : Squarefree e)
    (hne : d ≠ e) :
    Disjoint ((d ^ M).divisors.filter (fun n => d ∣ n))
      ((e ^ M).divisors.filter (fun n => e ∣ n)) := by
  rw [Finset.disjoint_left]
  intro m hm hmE
  have hd := sgRad_eq_of_mem_powerBlock hM hd0 hsqd hm
  have he := sgRad_eq_of_mem_powerBlock hM he0 hsqe hmE
  exact hne (hd.symm.trans he)

theorem Icc_subset_biUnion_powerBlock (R : ℕ) :
    Finset.Icc 1 R ⊆ (sgSquarefreeUpto R).biUnion
      (fun d => (d ^ R).divisors.filter (fun n => d ∣ n)) := by
  intro n hn
  have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnR : n ≤ R := (Finset.mem_Icc.mp hn).2
  let d : ℕ := sgRad n
  have hdpos : 0 < d := sgRad_pos n
  have hdle : d ≤ R := (sgRad_le_of_pos hnpos).trans hnR
  have hdmem : d ∈ sgSquarefreeUpto R := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, sgRad_squarefree n⟩
  exact Finset.mem_biUnion.mpr ⟨d, hdmem, mem_powerBlock_sgRad hnpos hnR⟩

theorem sum_sgH_Icc_le_sum_squarefree_radPowerSum (R : ℕ) (hR : 1 ≤ R) :
    (∑ n ∈ Finset.Icc 1 R, sgH n) ≤
      ∑ d ∈ sgSquarefreeUpto R, sgRadPowerSum R d := by
  let block : ℕ → Finset ℕ := fun d => (d ^ R).divisors.filter (fun n => d ∣ n)
  have hpair : (↑(sgSquarefreeUpto R) : Set ℕ).PairwiseDisjoint block := by
    intro d hd e he hne
    have hddata := Finset.mem_filter.mp hd
    have hedata := Finset.mem_filter.mp he
    exact disjoint_powerBlock_of_ne (by omega)
      (ne_of_gt (Finset.mem_Icc.mp hddata.1).1)
      (ne_of_gt (Finset.mem_Icc.mp hedata.1).1)
      hddata.2 hedata.2 hne
  have hsumsubset :=
    Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_biUnion_powerBlock R)
      (fun i hi hit => sgH_nonneg i)
  calc
    (∑ n ∈ Finset.Icc 1 R, sgH n) ≤
        ∑ n ∈ (sgSquarefreeUpto R).biUnion block, sgH n := hsumsubset
    _ = ∑ d ∈ sgSquarefreeUpto R, ∑ n ∈ block d, sgH n :=
        Finset.sum_biUnion hpair
    _ = ∑ d ∈ sgSquarefreeUpto R, sgRadPowerSum R d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rfl



theorem dvd_primorial_of_squarefree_le {d z : ℕ} (hsq : Squarefree d) (hdz : d ≤ z) :
    d ∣ primorial z :=
  hsq.dvd_primorial.trans (primorial_dvd_primorial hdz)

/-- For sufficiently high primorial height, the truncated Selberg denominator is
simply the sum over all positive squarefree integers up to the cutoff. -/
theorem truncatedSelbergDenominator_eq_sum_squarefree
    (x z R : ℕ) (hz : R ≤ z) :
    truncatedSelbergDenominator (sgBoundingSieve x z) R =
      ∑ d ∈ sgSquarefreeUpto R, (sgBoundingSieve x z).selbergTerms d := by
  have hset : (primorial z).divisors.filter (fun d => d ≤ R) = sgSquarefreeUpto R := by
    ext d
    constructor
    · intro hd
      have hddvd : d ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdle : d ≤ R := (Finset.mem_filter.mp hd).2
      have hsq : Squarefree d :=
        Squarefree.squarefree_of_dvd hddvd (squarefree_primorial z)
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, hsq⟩
    · intro hd
      have hdata := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hdata.1).1
      have hdle : d ≤ R := (Finset.mem_Icc.mp hdata.1).2
      have hsq : Squarefree d := hdata.2
      have hddvd : d ∣ primorial z :=
        dvd_primorial_of_squarefree_le hsq (hdle.trans hz)
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hddvd, primorial_ne_zero z⟩, hdle⟩
  unfold truncatedSelbergDenominator truncatedSelbergCarrier
  change (∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ R),
      (sgBoundingSieve x z).selbergTerms d) = _
  rw [hset]

theorem sum_squarefree_radPowerSum_le_truncatedSelbergDenominator
    (x z R : ℕ) (hz : R ≤ z) :
    (∑ d ∈ sgSquarefreeUpto R, sgRadPowerSum R d) ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  rw [truncatedSelbergDenominator_eq_sum_squarefree x z R hz]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdata := Finset.mem_filter.mp hd
  have hsq : Squarefree d := hdata.2
  have hdle : d ≤ R := (Finset.mem_Icc.mp hdata.1).2
  exact sgRadPowerSum_le_sgSelbergTerms R x z
    (dvd_primorial_of_squarefree_le hsq (hdle.trans hz))

/-- The radical expansion lower bound for the truncated Selberg denominator. -/
theorem sum_sgH_Icc_le_truncatedSelbergDenominator
    (x z R : ℕ) (hz : R ≤ z) (hR : 1 ≤ R) :
    (∑ n ∈ Finset.Icc 1 R, sgH n) ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  exact (sum_sgH_Icc_le_sum_squarefree_radPowerSum R hR).trans
    (sum_squarefree_radPowerSum_le_truncatedSelbergDenominator x z R hz)

theorem sgNu_odd_prime_pow_ge_div {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((k + 1 : ℝ) / (p : ℝ) ^ k) ≤ (sgNu p) ^ k := by
  rw [sgNu_apply_prime hp, ite_eq_right hp2]
  have hknat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hkreal : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hknat
  have hpnonneg : 0 ≤ (p : ℝ) := by positivity
  calc
    ((k + 1 : ℝ) / (p : ℝ) ^ k) ≤ (2 : ℝ) ^ k / (p : ℝ) ^ k :=
      div_le_div_of_nonneg_right hkreal (pow_nonneg hpnonneg k)
    _ = (2 / (p : ℝ)) ^ k := by rw [div_pow]

theorem tau_div_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) / n =
      ∏ p ∈ n.primeFactors,
        ((n.factorization p + 1 : ℝ) / (p : ℝ) ^ n.factorization p) := by
  have hcard : n.divisors.card =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) := Nat.card_divisors hn
  have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hncast : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast hnprod
  rw [hcard, ← hncast, Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_add, Nat.cast_one]

theorem two_not_dvd_of_odd {n : ℕ} (hodd : Odd n) : ¬ 2 ∣ n := by
  intro h2
  have heven : Even n := even_iff_two_dvd.mpr h2
  exact (Nat.not_even_iff_odd.mpr hodd) heven

theorem card_divisors_div_le_sgH_of_odd {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) :
    (n.divisors.card : ℝ) / n ≤ sgH n := by
  rw [tau_div_eq_prod_factorization hn]
  rw [sgH_apply_of_ne_zero hn, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod₀ (fun p hp => by positivity) fun p hp => ?_
  have hdata := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hdata.1
  have hp2 : p ≠ 2 := by
    intro hp_eq
    subst p
    exact two_not_dvd_of_odd hodd hdata.2.1
  exact sgNu_odd_prime_pow_ge_div hpprime hp2

theorem sum_divisorsAntidiagonal_inv_mul_eq_card_div {n : ℕ} (hn : n ≠ 0) :
    (∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) / (x.1 * x.2)) =
      (n.divisors.card : ℝ) / n := by
  rw [Nat.sum_divisorsAntidiagonal fun a b => (1 : ℝ) / (a * b)]
  trans ∑ d ∈ n.divisors, (1 : ℝ) / n
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hddvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hddvd
    have hmulr : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hmul
    rw [hmulr]
  · rw [Finset.sum_const]
    simp [nsmul_eq_mul, div_eq_mul_inv, mul_comm]

def sgOddUpto (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Odd

theorem sgOddUpto_eq_image (N : ℕ) :
    sgOddUpto N =
      (Finset.range ((N + 1) / 2)).image (fun j => 2 * j + 1) := by
  ext n
  constructor
  · intro hn
    have hdata := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hdata.1
    rcases hdata.2 with ⟨k, hk⟩
    refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · exact hk.symm
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ⟨k, rfl⟩⟩
    omega

/-- Positive odd integers whose square is at most `R`. -/
def sgOddSquareSide (R : ℕ) : Finset ℕ :=
  (sgOddUpto R).filter fun a => a * a ≤ R

def sgOddPairBox (R : ℕ) : Finset (ℕ × ℕ) :=
  (sgOddSquareSide R) ×ˢ (sgOddSquareSide R)

theorem disjoint_divisorsAntidiagonal_of_ne {m n : ℕ} (hne : m ≠ n) :
    Disjoint m.divisorsAntidiagonal n.divisorsAntidiagonal := by
  rw [Finset.disjoint_left]
  intro x hx hxn
  have hm := Nat.mem_divisorsAntidiagonal.mp hx
  have hn := Nat.mem_divisorsAntidiagonal.mp hxn
  exact hne (hm.1.symm.trans hn.1)

theorem oddPairBox_subset_biUnion_divisorsAntidiagonal (R : ℕ) :
    sgOddPairBox R ⊆ (sgOddUpto R).biUnion (fun n => n.divisorsAntidiagonal) := by
  intro x hx
  have hxA : x.1 ∈ sgOddSquareSide R := (Finset.mem_product.mp hx).1
  have hxB : x.2 ∈ sgOddSquareSide R := (Finset.mem_product.mp hx).2
  have hxAdata := Finset.mem_filter.mp hxA
  have hxBdata := Finset.mem_filter.mp hxB
  have hxAodd := (Finset.mem_filter.mp hxAdata.1).2
  have hxBodd := (Finset.mem_filter.mp hxBdata.1).2
  have hxApos : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxAdata.1).1).1
  have hxBpos : 0 < x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxBdata.1).1).1
  have hsqA : x.1 * x.1 ≤ R := hxAdata.2
  have hsqB : x.2 * x.2 ≤ R := hxBdata.2
  have hprodle : x.1 * x.2 ≤ R := by
    rcases le_or_gt x.1 x.2 with hab | hba
    · exact (Nat.mul_le_mul_right x.2 hab).trans hsqB
    · exact (Nat.mul_le_mul_left x.1 (Nat.le_of_lt hba)).trans hsqA
  have hprodpos : 0 < x.1 * x.2 := Nat.mul_pos hxApos hxBpos
  have hoddprod : Odd (x.1 * x.2) := hxAodd.mul hxBodd
  have hnmem : x.1 * x.2 ∈ sgOddUpto R :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprodpos, hprodle⟩, hoddprod⟩
  refine Finset.mem_biUnion.mpr ⟨x.1 * x.2, hnmem, ?_⟩
  exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ne_of_gt hprodpos⟩

theorem sum_oddPairBox_le_sum_odd_tau_div (R : ℕ) :
    (∑ x ∈ sgOddPairBox R, (1 : ℝ) / (x.1 * x.2)) ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  have hpair : (↑(sgOddUpto R) : Set ℕ).PairwiseDisjoint fun n => n.divisorsAntidiagonal := by
    intro m hm n hn hne
    exact disjoint_divisorsAntidiagonal_of_ne hne
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (oddPairBox_subset_biUnion_divisorsAntidiagonal R)
    (fun i hi hit => show 0 ≤ (1 : ℝ) / (i.1 * i.2) by positivity)
  calc
    (∑ x ∈ sgOddPairBox R, (1 : ℝ) / (x.1 * x.2)) ≤
        ∑ x ∈ (sgOddUpto R).biUnion (fun n => n.divisorsAntidiagonal),
          (1 : ℝ) / (x.1 * x.2) := hsub
    _ = ∑ n ∈ sgOddUpto R,
          ∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) / (x.1 * x.2) :=
        Finset.sum_biUnion hpair
    _ = ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact sum_divisorsAntidiagonal_inv_mul_eq_card_div (ne_of_gt hnpos)

theorem sum_oddPairBox_eq_sq (R : ℕ) :
    (∑ x ∈ sgOddPairBox R, (1 : ℝ) / (x.1 * x.2)) =
      (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 := by
  unfold sgOddPairBox
  rw [Finset.sum_product]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine Finset.sum_congr rfl fun b hb => ?_
  change (1 : ℝ) / (a * b) = (1 : ℝ) / a * ((1 : ℝ) / b)
  exact (one_div_mul_one_div (a : ℝ) (b : ℝ)).symm

theorem sq_sum_inv_oddSide_le_sum_odd_tau_div (R : ℕ) :
    (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n := by
  rw [← sum_oddPairBox_eq_sq R]
  exact sum_oddPairBox_le_sum_odd_tau_div R


/-- Step 4 of the denominator estimate: the odd divisor sum dominates the
square of the odd reciprocal sum over the square side. -/
theorem sum_tau_div_odd_ge_sq (R : ℕ) :
    (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 ≤
      ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n :=
  sq_sum_inv_oddSide_le_sum_odd_tau_div R

theorem half_sum_inv_succ_le_sum_inv_odd (N : ℕ) :
    (1 / 2 : ℝ) * (∑ j ∈ Finset.range ((N + 1) / 2), (1 : ℝ) / (j + 1)) ≤
      ∑ a ∈ sgOddUpto N, (1 : ℝ) / a := by
  rw [sgOddUpto_eq_image]
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hpos : 0 < (2 * (j + 1) : ℝ) := by positivity
    have hlenat : 2 * j + 1 ≤ 2 * (j + 1) := by omega
    have hle : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (j + 1 : ℝ) := by
      exact_mod_cast hlenat
    calc
      (1 / 2 : ℝ) * ((1 : ℝ) / (j + 1)) = (1 : ℝ) / (2 * (j + 1)) := by
        rw [div_mul_div_comm]
        simp
      _ ≤ (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
        exact one_div_le_one_div_of_le
          (by positivity : 0 < ((2 * j + 1 : ℕ) : ℝ)) hle
  · intro a ha b hb hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega

theorem harmonic_real_eq_sum_range (m : ℕ) :
    (harmonic m : ℝ) = ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) := by
  rw [harmonic]
  norm_num

theorem half_log_half_le_sum_inv_odd {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * Real.log ((N : ℝ) / 2) ≤
      ∑ a ∈ sgOddUpto N, (1 : ℝ) / a := by
  let m : ℕ := (N + 1) / 2
  have hbase := half_sum_inv_succ_le_sum_inv_odd N
  have hhar : (harmonic m : ℝ) =
      ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) := harmonic_real_eq_sum_range m
  rw [← hhar] at hbase
  have hNle : N ≤ 2 * (m + 1) := by
    dsimp [m]
    omega
  have hleR : (N : ℝ) / 2 ≤ (m + 1 : ℝ) := by
    have hcast : (N : ℝ) ≤ 2 * (m + 1 : ℝ) := by exact_mod_cast hNle
    nlinarith
  have hposN : 0 < (N : ℝ) / 2 := by positivity
  have hlogmono : Real.log ((N : ℝ) / 2) ≤ Real.log (m + 1 : ℝ) :=
    Real.log_le_log hposN hleR
  have hloghar : Real.log (m + 1 : ℝ) ≤ (harmonic m : ℝ) := by
    exact_mod_cast log_add_one_le_harmonic m
  have hmain : (1 / 2 : ℝ) * Real.log ((N : ℝ) / 2) ≤
      (1 / 2 : ℝ) * (harmonic m : ℝ) := by
    exact mul_le_mul_of_nonneg_left (hlogmono.trans hloghar) (by norm_num)
  exact hmain.trans hbase

noncomputable def sgDyadicSide (R : ℕ) : ℕ := 2 ^ (Nat.log 2 R / 2)

theorem sgDyadicSide_sq_le {R : ℕ} (hR : R ≠ 0) :
    sgDyadicSide R * sgDyadicSide R ≤ R := by
  unfold sgDyadicSide
  rw [← pow_two, ← pow_mul]
  have h2k : (Nat.log 2 R / 2) * 2 ≤ Nat.log 2 R := by omega
  exact (Nat.pow_le_pow_right (by omega : 0 < 2) h2k).trans
    (Nat.pow_log_le_self 2 hR)

theorem log_sgDyadicSide_div_two (R : ℕ) :
    Real.log ((sgDyadicSide R : ℝ) / 2) =
      ((Nat.log 2 R / 2 : ℕ) : ℝ) * Real.log 2 - Real.log 2 := by
  unfold sgDyadicSide
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpowne : (((2 ^ (Nat.log 2 R / 2) : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [Real.log_div hpowne h2ne]
  have hcast : (((2 ^ (Nat.log 2 R / 2) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (Nat.log 2 R / 2) := by norm_cast
  rw [hcast, Real.log_pow]

theorem half_log_sub_two_log_two_lt_log_dyadicSide_div_two
    {R : ℕ} (hR : R ≠ 0) :
    (1 / 2 : ℝ) * Real.log R - 2 * Real.log 2 <
      Real.log ((sgDyadicSide R : ℝ) / 2) := by
  have huppernat : R < 2 ^ (Nat.log 2 R).succ :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two R
  have hupperreal : (R : ℝ) < ((2 ^ (Nat.log 2 R).succ : ℕ) : ℝ) := by
    exact_mod_cast huppernat
  have hRpos : 0 < (R : ℝ) := by positivity
  have hloglt : Real.log R < Real.log (((2 ^ (Nat.log 2 R).succ : ℕ) : ℝ)) :=
    Real.log_lt_log hRpos hupperreal
  have hpowcast : ((2 ^ (Nat.log 2 R).succ : ℕ) : ℝ) =
      (2 : ℝ) ^ (Nat.log 2 R).succ := by norm_cast
  rw [hpowcast, Real.log_pow] at hloglt
  have hdivnat : Nat.log 2 R + 1 ≤ 2 * ((Nat.log 2 R / 2) + 1) := by
    omega
  have hdivreal : (Nat.log 2 R + 1 : ℝ) ≤
      2 * (((Nat.log 2 R / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hdivnat
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [log_sgDyadicSide_div_two]
  norm_num [Nat.succ_eq_add_one] at hloglt hdivreal
  nlinarith

theorem quarter_log_le_log_dyadicSide_div_two {R : ℕ} (hR : 256 ≤ R) :
    (Real.log R) / 4 ≤ Real.log ((sgDyadicSide R : ℝ) / 2) := by
  have hR0 : R ≠ 0 := by omega
  have hstrict := half_log_sub_two_log_two_lt_log_dyadicSide_div_two hR0
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hleR : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlogle : Real.log (256 : ℝ) ≤ Real.log R :=
    Real.log_le_log (by norm_num) hleR
  nlinarith


/-! ## Combining the finite divisor estimates -/

theorem sum_tau_div_odd_le_sum_sgH_odd (R : ℕ) :
    (∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n) ≤
      ∑ n ∈ sgOddUpto R, sgH n := by
  refine Finset.sum_le_sum fun n hn => ?_
  have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hnodd : Odd n := (Finset.mem_filter.mp hn).2
  exact card_divisors_div_le_sgH_of_odd (ne_of_gt hnpos) hnodd

theorem sum_sgH_odd_le_sum_sgH_Icc (R : ℕ) :
    (∑ n ∈ sgOddUpto R, sgH n) ≤ ∑ n ∈ Finset.Icc 1 R, sgH n := by
  have hsub : sgOddUpto R ⊆ Finset.Icc 1 R := by
    intro n hn
    exact (Finset.mem_filter.mp hn).1
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n hn hnot => sgH_nonneg n)

/-- Step 3 of the denominator estimate: after discarding even integers,
the Sophie Germain prime-power weight dominates the divisor weight. -/
theorem sum_h_ge_sum_tau_div_odd (R : ℕ) :
    (∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n) ≤
      ∑ n ∈ Finset.Icc 1 R, sgH n :=
  (sum_tau_div_odd_le_sum_sgH_odd R).trans (sum_sgH_odd_le_sum_sgH_Icc R)

/-- Step 5 of the denominator estimate: the odd reciprocal sum is at least
half the logarithm of half the cutoff. -/
theorem sum_inv_odd_ge_half_log {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * Real.log ((N : ℝ) / 2) ≤
      ∑ a ∈ sgOddUpto N, (1 : ℝ) / a :=
  half_log_half_le_sum_inv_odd hN

theorem sq_sum_inv_oddSide_le_truncatedSelbergDenominator
    (x z R : ℕ) (hz : R ≤ z) (hR : 1 ≤ R) :
    (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  calc
    (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 ≤
        ∑ n ∈ sgOddUpto R, (n.divisors.card : ℝ) / n :=
      sq_sum_inv_oddSide_le_sum_odd_tau_div R
    _ ≤ ∑ n ∈ Finset.Icc 1 R, sgH n := sum_h_ge_sum_tau_div_odd R
    _ ≤ truncatedSelbergDenominator (sgBoundingSieve x z) R :=
      sum_sgH_Icc_le_truncatedSelbergDenominator x z R hz hR

theorem sgOddUpto_dyadicSide_subset_squareSide {R : ℕ} (hR : R ≠ 0) :
    sgOddUpto (sgDyadicSide R) ⊆ sgOddSquareSide R := by
  intro a ha
  have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have haT : a ≤ sgDyadicSide R := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have haodd : Odd a := (Finset.mem_filter.mp ha).2
  have hsqa : a * a ≤ sgDyadicSide R * sgDyadicSide R := Nat.mul_le_mul haT haT
  have hsqR : a * a ≤ R := hsqa.trans (sgDyadicSide_sq_le hR)
  have haR : a ≤ R := (Nat.le_mul_self a).trans hsqR
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, haR⟩, haodd⟩, hsqR⟩

theorem sum_inv_dyadicSide_le_sum_inv_squareSide {R : ℕ} (hR : R ≠ 0) :
    (∑ a ∈ sgOddUpto (sgDyadicSide R), (1 : ℝ) / a) ≤
      ∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a := by
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (sgOddUpto_dyadicSide_subset_squareSide hR)
    (fun a ha hnot => by positivity)

theorem eighth_log_le_sum_inv_odd_dyadicSide {R : ℕ} (hR : 256 ≤ R) :
    (Real.log R) / 8 ≤
      ∑ a ∈ sgOddUpto (sgDyadicSide R), (1 : ℝ) / a := by
  have hR0 : R ≠ 0 := by omega
  have hL8 : 8 ≤ Nat.log 2 R := by
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hR0).mpr (by omega)
  have hk1 : 1 ≤ Nat.log 2 R / 2 := by omega
  have ht2 : 2 ≤ sgDyadicSide R := by
    unfold sgDyadicSide
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hk1
    simpa using hp
  have hhalf := sum_inv_odd_ge_half_log (N := sgDyadicSide R) ht2
  have hquarter := quarter_log_le_log_dyadicSide_div_two hR
  nlinarith

/-- The explicit logarithmic lower bound for the truncated Selberg denominator.
Here the explicit constants are `R₀ = 256` and `K = 64`. -/
theorem truncatedSelbergDenominator_ge_log_sq
    (x z R : ℕ) (hz : R ≤ z) (hR : 256 ≤ R) :
    (Real.log R) ^ 2 / 64 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) R := by
  have hR0 : R ≠ 0 := by omega
  have hR1 : 1 ≤ R := by omega
  have hdia := eighth_log_le_sum_inv_odd_dyadicSide hR
  have hsubsum := sum_inv_dyadicSide_le_sum_inv_squareSide hR0
  have hlogpos : 0 < Real.log R := by
    apply Real.log_pos
    have : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    norm_num at this ⊢
    linarith
  have hlower_le_side :
      (Real.log R) / 8 ≤ ∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a :=
    hdia.trans hsubsum
  have hnonneg : 0 ≤ (Real.log R) / 8 := by positivity
  have hsq := pow_le_pow_left₀ hnonneg hlower_le_side 2
  calc
    (Real.log R) ^ 2 / 64 = ((Real.log R) / 8) ^ 2 := by ring
    _ ≤ (∑ a ∈ sgOddSquareSide R, (1 : ℝ) / a) ^ 2 := hsq
    _ ≤ truncatedSelbergDenominator (sgBoundingSieve x z) R :=
      sq_sum_inv_oddSide_le_truncatedSelbergDenominator x z R hz hR1


end PsiQ2
