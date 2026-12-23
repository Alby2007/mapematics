import PsiQ2.SophieGermain.LowerBound.FundamentalLemma
import PsiQ2.SophieGermain.LowerBound.ChenDistribution

/-!
# The first positive count: primes `p` with `2p + 1` free of small prime factors (Brief 72)

The fundamental lemma (`FundamentalLemma.lean`) applied to the sequence
`A = {2p + 1 : x < p ⩽ 2x, p prime}` with:

* the density `g(q) = 1/(q − 1)` on the odd primes (`ν(q) = q/(q − 1)`, GSM 203
  Example 18.4), and `g(2) = 0` because `2p + 1` is odd;
* main term `X = Σ_{x ⩽ n < 2x} 1/log(n + 1)` (`msLogWeightSum`) and remainder
  `r_d = msRemainder x d`, exactly Brief 71's quantities;
* level `D = x^{1/2 − 1/1000}` and sifting limit `z = x^{50/399} = x^{1/7.98}`, so
  `s = log D/log z = 0.499 · 7.98 ≈ 3.982 > 799/201 ≈ 3.975`;
* a fixed `w = exp(10⁴ C₀)`, so that `C₀/log w = 10⁻⁴` exactly.

The remainder sum is bounded by `chenRemainder_sum_le_of_siegelWalfisz` (Brief 71),
which is where `siegelWalfisz_obligation` enters. Everything here is conditional on
that hypothesis, and the constant `c` is not effective.
-/

namespace PsiQ2.ChenPositiveCount

open Finset PsiQ2.FundamentalLemma PsiQ2.MertensTwoSided

attribute [local instance] Classical.propDecidable

/-! ### The instance -/

/-- The sifting limit `z = x^{50/399}`. -/
noncomputable def zReal (x : ℕ) : ℝ := (x : ℝ) ^ (50 / 399 : ℝ)

/-- The integer sifting level `⌊x^{50/399}⌋`: we sift by the primes up to it. -/
noncomputable def zLevel (x : ℕ) : ℕ := ⌊zReal x⌋₊

/-- The fixed small-prime cut-off `w = exp(10⁴ C₀)`. -/
noncomputable def wFix : ℝ := Real.exp (10000 * dimConst)

/-- The odd primes up to `N`. -/
def oddPrimesLE (N : ℕ) : Finset ℕ := (range (N + 1)).filter fun q => q.Prime ∧ q ≠ 2

/-- The density `g(q) = 1/(q − 1)`. -/
noncomputable def gInst (q : ℕ) : ℝ := 1 / ((q : ℝ) - 1)

theorem mem_oddPrimesLE {N q : ℕ} : q ∈ oddPrimesLE N ↔ q ≤ N ∧ q.Prime ∧ q ≠ 2 := by
  simp only [oddPrimesLE, mem_filter, mem_range, Nat.lt_succ_iff]

theorem three_le_of_mem {N q : ℕ} (hq : q ∈ oddPrimesLE N) : 3 ≤ q := by
  obtain ⟨-, hp, h2⟩ := mem_oddPrimesLE.mp hq
  have := hp.two_le; omega

theorem zReal_nonneg (x : ℕ) : 0 ≤ zReal x := Real.rpow_nonneg (Nat.cast_nonneg x) _

theorem dimConst_ge_one : 1 ≤ dimConst := by
  unfold dimConst
  have := Real.add_one_le_exp 32
  nlinarith

theorem two_le_wFix : 2 ≤ wFix := by
  unfold wFix
  have := Real.add_one_le_exp (10000 * dimConst)
  have := dimConst_ge_one
  linarith

theorem log_wFix : Real.log wFix = 10000 * dimConst := by unfold wFix; rw [Real.log_exp]

/-- **The instance satisfies the hypotheses of the fundamental lemma** as soon as
`w ⩽ z`: GSM Axiom 2 is `prod_inv_one_sub_le` (Brief 72 WS2). Unconditional. -/
theorem setup_inst (x : ℕ) (hw : wFix ≤ zReal x) :
    SieveSetup (oddPrimesLE (zLevel x)) gInst (zReal x) wFix dimConst where
  prime_le q hq := by
    obtain ⟨hle, hp, -⟩ := mem_oddPrimesLE.mp hq
    exact ⟨hp, (Nat.cast_le.mpr hle).trans (Nat.floor_le (zReal_nonneg x))⟩
  density q hq := by
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_of_mem hq
    unfold gInst
    have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one h1]; linarith
  dimension y₁ h1 h12 := by
    refine prod_inv_one_sub_le y₁ (zReal x) h1 h12 _ fun p hp => ?_
    obtain ⟨hpP, hyp⟩ := mem_filter.mp hp
    obtain ⟨hle, hpr, h2⟩ := mem_oddPrimesLE.mp hpP
    exact ⟨hpr, h2, hyp, (Nat.cast_le.mpr hle).trans (Nat.floor_le (zReal_nonneg x))⟩
  two_le_w := two_le_wFix
  w_le_y := hw
  C_nonneg := dimConst_pos.le
  C_small := by
    rw [log_wFix]
    have := dimConst_pos
    rw [div_le_iff₀ (by positivity)]
    linarith

/-! ### Counts along the support -/

/-- `φ(∏ S) = ∏_{q∈S} (q − 1)` for a set of primes. -/
theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ((∏ q ∈ S, q).totient : ℝ) = ∏ q ∈ S, ((q : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hap : a.Prime := hS a (mem_insert_self a s)
    have hnd : ¬ a ∣ ∏ q ∈ s, q := by
      intro hd
      obtain ⟨q, hq, haq⟩ := (Prime.dvd_finsetProd_iff hap.prime _).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hap (hs q hq)).mp haq
      exact ha (this ▸ hq)
    rw [prod_insert ha, prod_insert ha, Nat.totient_mul_of_prime_of_not_dvd hap hnd]
    push_cast
    rw [ih hs, Nat.cast_sub hap.one_le]
    simp

/-- Divisibility by every prime of `S` is divisibility by `∏ S`. -/
theorem forall_dvd_iff_prod_dvd (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (n : ℕ) :
    (∀ q ∈ S, q ∣ n) ↔ (∏ q ∈ S, q) ∣ n :=
  ⟨fun h => prod_primes_dvd n (fun q hq => (hS q hq).prime) h,
    fun h _ hq => (dvd_prod_of_mem _ hq).trans h⟩

/-- The primes of `(x, 2x]`. -/
def primesIn (x : ℕ) : Finset ℕ := (Ico (x + 1) (2 * x + 1)).filter Nat.Prime

/-- **The counts along the support** are Brief 71's `msPrimeAPCount`, split as
`X ∏ g + r`. -/
theorem count_eq (x : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ((((primesIn x).filter fun p => ∀ q ∈ S, q ∣ 2 * p + 1).card : ℕ) : ℝ) =
      msLogWeightSum x * ∏ q ∈ S, gInst q + msRemainder x (∏ q ∈ S, q) := by
  have hcard : ((primesIn x).filter fun p => ∀ q ∈ S, q ∣ 2 * p + 1).card =
      msPrimeAPCount x (∏ q ∈ S, q) := by
    unfold primesIn msPrimeAPCount
    congr 1
    ext p
    simp only [mem_filter]
    rw [forall_dvd_iff_prod_dvd S hS]
    tauto
  rw [hcard]
  unfold msRemainder
  have hg : ∏ q ∈ S, gInst q = 1 / ((∏ q ∈ S, q).totient : ℝ) := by
    rw [totient_prod_primes S hS, one_div, ← prod_inv_distrib]
    exact prod_congr rfl fun _ _ => by unfold gInst; rw [one_div]
  rw [hg]
  ring

/-- The sifted count of the fundamental lemma is at most the count of the endpoint. -/
theorem sifted_le_endpoint (x : ℕ) :
    (((primesIn x).filter fun p => ∀ q ∈ oddPrimesLE (zLevel x), ¬ q ∣ 2 * p + 1).card) ≤
      ((Ioc x (2 * x)).filter fun p =>
        p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card := by
  refine card_le_card fun p hp => ?_
  obtain ⟨hpI, hcop⟩ := mem_filter.mp hp
  obtain ⟨hpIco, hpr⟩ := mem_filter.mp hpI
  rw [mem_filter, mem_Ioc]
  obtain ⟨h1, h2⟩ := mem_Ico.mp hpIco
  refine ⟨⟨by omega, by omega⟩, hpr, ?_⟩
  unfold primorial
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hqr, hqp⟩ := mem_filter.mp hq
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
  by_cases h2q : q = 2
  · rw [h2q]; omega
  · exact hcop q (mem_oddPrimesLE.mpr ⟨Nat.lt_succ_iff.mp (mem_range.mp hqr), hqp, h2q⟩)

/-- The support of the weights maps injectively into the odd moduli up to `D`. -/
theorem remainder_sum_le (x : ℕ)
    (hsupp : ∀ S ∈ Dset (oddPrimesLE (zLevel x)) (zReal x) wFix,
      (∏ q ∈ S, (q : ℝ)) ≤ 2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)) :
    ∑ S ∈ Dset (oddPrimesLE (zLevel x)) (zReal x) wFix, |msRemainder x (∏ q ∈ S, q)| ≤
      ∑ r ∈ (Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)⌋₊).filter (fun r => Odd r),
        |msRemainder x r| := by
  set Ds := Dset (oddPrimesLE (zLevel x)) (zReal x) wFix
  have hsub : ∀ S ∈ Ds, S ⊆ oddPrimesLE (zLevel x) := fun S hS =>
    mem_powerset.mp (mem_filter.mp hS).1
  have hprime : ∀ S ∈ Ds, ∀ q ∈ S, q.Prime := fun S hS q hq =>
    (mem_oddPrimesLE.mp (hsub S hS hq)).2.1
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) Ds := by
    intro S hS S' hS' hSS'
    have h1 := Nat.primeFactors_prod (hprime S hS)
    have h2 := Nat.primeFactors_prod (hprime S' hS')
    simp only at hSS'
    rw [← h1, ← h2, hSS']
  rw [← sum_image (f := fun r => |msRemainder x r|) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro r hr
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hr
  rw [mem_filter, mem_Icc]
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hprime S hS q hq).pos
  refine ⟨⟨hpos, Nat.le_floor ?_⟩, ?_⟩
  · push_cast; exact hsupp S hS
  · refine prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one ?_
    intro q hq
    obtain ⟨-, hp, h2⟩ := mem_oddPrimesLE.mp (hsub S hS hq)
    exact hp.odd_of_ne_two h2

/-! ### Size of the main term -/

theorem zReal_eq_exp (x : ℕ) (hx : 1 ≤ x) : zReal x = Real.exp (50 / 399 * Real.log x) := by
  unfold zReal
  rw [Real.rpow_def_of_pos (by exact_mod_cast hx), mul_comm]

/-- `X ⩾ x/log(2x)`. -/
theorem msLogWeightSum_ge (x : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) / Real.log (2 * x) ≤ msLogWeightSum x := by
  unfold msLogWeightSum
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hcard : (Ico x (2 * x)).card = x := by rw [Nat.card_Ico]; omega
  calc (x : ℝ) / Real.log (2 * x) = ∑ n ∈ Ico x (2 * x), (1 : ℝ) / Real.log (2 * x) := by
        rw [sum_const, hcard, nsmul_eq_mul]; ring
    _ ≤ ∑ n ∈ Ico x (2 * x), (1 : ℝ) / Real.log (n + 1) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := mem_Ico.mp hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hx.trans h1
        have hn2 : (n : ℝ) + 1 ≤ 2 * x := by
          have : n + 1 ≤ 2 * x := h2
          exact_mod_cast this
        exact one_div_le_one_div_of_le (Real.log_pos (by linarith))
          (Real.log_le_log (by linarith) hn2)

/-- `V = ∏_{2 < q ⩽ N} (1 − 1/(q − 1)) ⩾ c₀/log N` (Brief 72 WS2). -/
theorem V_ge (N : ℕ) (hN : 2 ≤ N) :
    vConst / Real.log N ≤ ∏ q ∈ oddPrimesLE N, (1 - gInst q) := by
  have hset : oddPrimesLE N = (Ioc 2 N).filter Nat.Prime := by
    ext q
    simp only [mem_oddPrimesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hle, hp, h2⟩; exact ⟨⟨by have := hp.two_le; omega, hle⟩, hp⟩
    · rintro ⟨⟨h2, hle⟩, hp⟩; exact ⟨hle, hp, by omega⟩
  rw [hset]
  exact prod_one_sub_ge N hN

/-- The margin `δ = 499/1000 − (799/201)(50/399) > 0` between the level and the
support exponent. -/
theorem delta_pos : (0 : ℝ) < 499 / 1000 - 799 / 201 * (50 / 399) := by norm_num

/-- **The support lies below `D`.** Once `w ⩽ z` and `(log 4) w ⩽ δ log x`, every
`d` in the support of the weights is at most `x^{1/2 − 1/1000}`. -/
theorem supp_le (x : ℕ) (hx : 1 ≤ x) (hw : wFix ≤ zReal x)
    (hδ : Real.log 4 * wFix ≤ (499 / 1000 - 799 / 201 * (50 / 399)) * Real.log x)
    (S : Finset ℕ) (hS : S ∈ Dset (oddPrimesLE (zLevel x)) (zReal x) wFix) :
    (∏ q ∈ S, (q : ℝ)) ≤ 2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ) := by
  have hw2 := two_le_wFix
  obtain ⟨hSP, hlog⟩ := Dset_log_le _ (zReal x) wFix (by linarith) (by linarith)
    (setup_inst x hw).prime_le S hS
  have hlz : Real.log (zReal x) = 50 / 399 * Real.log x := by
    rw [zReal_eq_exp x hx, Real.log_exp]
  rw [hlz] at hlog
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hpos : 0 < ∏ q ∈ S, (q : ℝ) := prod_pos fun q hq => by
    have := (mem_oddPrimesLE.mp (hSP hq)).2.1.pos
    exact_mod_cast this
  have hle : Real.log (∏ q ∈ S, (q : ℝ)) ≤ Real.log ((x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)) := by
    rw [Real.log_rpow hx0]
    linarith
  have h1 := (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hx0 _)).mp hle
  have h2 : 0 ≤ (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
  linarith

/-! ### The endpoints -/

/-- The threshold for `log x` in the eventual statements. -/
noncomputable def logThreshold : ℝ :=
  max (max (399 / 50 * Real.log wFix)
    (Real.log 4 * wFix / (499 / 1000 - 799 / 201 * (50 / 399)))) (max (20 / vConst) 1)

theorem two_le_of_one_le_log {x : ℕ} (h : 1 ≤ Real.log x) : 2 ≤ x := by
  by_contra hc
  have hx : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
  have := Real.log_nonpos (Nat.cast_nonneg x) hx
  linarith

/-- The closing arithmetic: `X V/5 − x/(log x)³ ⩾ (c₀/20) x/(log x)²`. -/
theorem final_arith (x lx v XV R cnt : ℝ) (hx : 0 < x) (hlx : 0 < lx) (hv : 0 < v)
    (hK : 20 / v ≤ lx) (hXV : x / (2 * lx) * (v / lx) ≤ XV)
    (hR : R ≤ x / lx ^ 3) (hcnt : XV / 5 - R ≤ cnt) :
    v / 20 * x / lx ^ 2 ≤ cnt := by
  have he1 : x / (2 * lx) * (v / lx) = v / 2 * (x / lx ^ 2) := by field_simp
  have he2 : x / lx ^ 3 = (x / lx ^ 2) / lx := by field_simp
  have hu0 : 0 < x / lx ^ 2 := by positivity
  have he3 : (x / lx ^ 2) / lx ≤ v / 20 * (x / lx ^ 2) := by
    rw [div_le_iff₀ hlx]
    have : 20 ≤ v * lx := by rwa [div_le_iff₀ hv, mul_comm] at hK
    nlinarith
  have hgoal : v / 20 * x / lx ^ 2 = v / 20 * (x / lx ^ 2) := by ring
  rw [hgoal]
  linarith

/-- The count at one `x`, from the fundamental lemma and a remainder bound. -/
theorem count_ge_at (x : ℕ) (hK : logThreshold ≤ Real.log x)
    (hrem : ∑ r ∈ (Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - 1 / 1000 : ℝ)⌋₊).filter (fun r => Odd r),
      |msRemainder x r| ≤ x / Real.log x ^ 3) :
    vConst / 20 * x / Real.log x ^ 2 ≤
      (((Finset.Ioc x (2 * x)).filter fun p =>
          p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card : ℝ) := by
  have hv := vConst_pos
  have hK1 : 399 / 50 * Real.log wFix ≤ Real.log x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hK2 : Real.log 4 * wFix / (499 / 1000 - 799 / 201 * (50 / 399)) ≤ Real.log x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hK3 : 20 / vConst ≤ Real.log x := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK4 : 1 ≤ Real.log x := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hx2 : 2 ≤ x := two_le_of_one_le_log hK4
  have hx1 : 1 ≤ x := by omega
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hlx0 : 0 < Real.log x := by linarith
  have hwz : wFix ≤ zReal x := by
    rw [zReal_eq_exp x hx1, ← Real.exp_log (show 0 < wFix by linarith [two_le_wFix])]
    exact Real.exp_le_exp.mpr (by linarith)
  have hδ : Real.log 4 * wFix ≤ (499 / 1000 - 799 / 201 * (50 / 399)) * Real.log x := by
    have := delta_pos
    rw [div_le_iff₀ this] at hK2
    linarith
  have hS := setup_inst x hwz
  have hX := msLogWeightSum_ge x hx1
  have hX0 : 0 ≤ msLogWeightSum x :=
    (div_nonneg (Nat.cast_nonneg x) (Real.log_nonneg (by linarith))).trans hX
  have hFL := fundamental_lemma_lower hS (primesIn x) (fun p => 2 * p + 1) (msLogWeightSum x)
    hX0 (fun S => msRemainder x (∏ q ∈ S, q)) ?_
  rotate_left
  · intro S hS'
    convert count_eq x S (fun q hq =>
      (mem_oddPrimesLE.mp ((mem_powerset.mp (mem_filter.mp hS').1) hq)).2.1) using 3
    ext p; simp only [mem_filter]
  have hrem' := (remainder_sum_le x (supp_le x hx1 hwz hδ)).trans hrem
  have hend : ((((primesIn x).filter fun p =>
      ∀ q ∈ oddPrimesLE (zLevel x), ¬ q ∣ 2 * p + 1).card : ℕ) : ℝ) ≤
      (((Finset.Ioc x (2 * x)).filter fun p =>
        p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card : ℝ) :=
    Nat.cast_le.mpr (sifted_le_endpoint x)
  have hl2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hxr
    linarith
  have hX2 : (x : ℝ) / (2 * Real.log x) ≤ msLogWeightSum x :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg x) (Real.log_pos (by linarith)) hl2x).trans hX
  have hz2 : 2 ≤ zLevel x := Nat.le_floor (by norm_num; linarith [two_le_wFix])
  have hzx : (zLevel x : ℝ) ≤ x := by
    refine (Nat.floor_le (zReal_nonneg x)).trans ?_
    unfold zReal
    calc (x : ℝ) ^ (50 / 399 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one _
  have hlN : Real.log (zLevel x) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < zLevel x)) hzx
  have hlN0 : 0 < Real.log (zLevel x) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < zLevel x))
  have hV2 : vConst / Real.log x ≤ ∏ q ∈ oddPrimesLE (zLevel x), (1 - gInst q) :=
    (div_le_div_of_nonneg_left hv.le hlN0 hlN).trans (V_ge (zLevel x) hz2)
  have hXV : (x : ℝ) / (2 * Real.log x) * (vConst / Real.log x) ≤
      msLogWeightSum x * ∏ q ∈ oddPrimesLE (zLevel x), (1 - gInst q) :=
    mul_le_mul hX2 hV2 (by positivity) hX0
  have hcnt : msLogWeightSum x * (∏ q ∈ oddPrimesLE (zLevel x), (1 - gInst q)) / 5 -
      ∑ S ∈ Dset (oddPrimesLE (zLevel x)) (zReal x) wFix, |msRemainder x (∏ q ∈ S, q)| ≤
      (((Finset.Ioc x (2 * x)).filter fun p =>
        p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card : ℝ) := by
    refine hFL.trans ?_
    convert hend using 3
  exact final_arith x (Real.log x) vConst _ _ _ (by linarith) hlx0 hv hK3 hXV hrem' hcnt

/-- **A positive proportion of the primes `p ∈ (x, 2x]` have `2p + 1` free of prime
factors up to `x^{50/399}`**, conditional on `siegelWalfisz_obligation`:

`#{x < p ⩽ 2x : p prime, (2p + 1, ∏_{q ⩽ z} q) = 1} ⩾ c x/(log x)²`, `z = ⌊x^{50/399}⌋`.

The fundamental lemma (`fundamental_lemma_lower`, unconditional) gives the main term
`X V/5 ≫ x/(log x)²`; the remainder sum is Brief 71's
`chenRemainder_sum_le_of_siegelWalfisz`, the only place the hypothesis enters. A
known result, of the type of GSM 203 Corollary 18.13, and far weaker than Chen's
theorem. It is a lower bound for primes `p`, not for sieve survivors, and it says
nothing about Sophie Germain primes. The constant `c = c₀/20` is explicit, but the
range of `x` comes from Siegel–Walfisz and is not effective. -/
theorem chenType_positiveCount_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
      c * x / Real.log x ^ 2 ≤
        (((Finset.Ioc x (2 * x)).filter fun p =>
            p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ :=
    ChenDistribution.chenRemainder_sum_le_of_siegelWalfisz h 3 (1 / 1000) (by norm_num)
      (by norm_num)
  refine ⟨vConst / 20, by have := vConst_pos; positivity, ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    logThreshold
  filter_upwards [hlog, Filter.eventually_ge_atTop x₀] with x hK hx
  have hr := hx₀ x hx
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr
  exact count_ge_at x hK hr

/-- **Infinitely many primes `p` with `Ω(2p + 1) ⩽ 7`**, conditional on
`siegelWalfisz_obligation`. Every prime factor of a survivor `2p + 1` exceeds
`z = x^{50/399}`, and `z^8 = x^{400/399} > 4x + 1 ⩾ 2p + 1` for large `x`, so
`2p + 1` has at most seven prime factors counted with multiplicity. A known result
of the type of GSM 203 Corollary 18.13, far weaker than Chen's theorem (which gives
`Ω ⩽ 2`). It is not about Sophie Germain primes and is not evidence for the Sophie
Germain conjecture; the Brun survivor bound remains the project's only unconditional
lower bound. -/
theorem exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz
    (h : siegelWalfisz_obligation) (P₀ : ℕ) :
    ∃ p, P₀ < p ∧ p.Prime ∧ ArithmeticFunction.cardFactors (2 * p + 1) ≤ 7 := by
  obtain ⟨c, hc, hev⟩ := chenType_positiveCount_of_siegelWalfisz h
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (399 * Real.log 5)
  obtain ⟨x, hcount, hK, hxP⟩ :=
    (hev.and (hlog.and (Filter.eventually_ge_atTop (P₀ + 2)))).exists
  simp only [Function.comp_apply] at hK
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast (by omega : 2 ≤ x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : 0 < c * x / Real.log x ^ 2 := by positivity
  have hcard : 0 < ((Finset.Ioc x (2 * x)).filter fun p =>
      p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card := by
    have := lt_of_lt_of_le hpos hcount
    exact_mod_cast this
  obtain ⟨p, hp⟩ := card_pos.mp hcard
  obtain ⟨hpI, hpr, hcop⟩ := mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := mem_Ioc.mp hpI
  refine ⟨p, by omega, hpr, ?_⟩
  by_contra hΩ
  rw [not_le] at hΩ
  set N := zLevel x with hN
  have hn0 : 2 * p + 1 ≠ 0 := by omega
  -- every prime factor exceeds `N`
  have hfac : ∀ q ∈ (2 * p + 1).primeFactorsList, N + 1 ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqd := Nat.dvd_of_mem_primeFactorsList hq
    by_contra hlt
    rw [not_le] at hlt
    have hdiv : q ∣ primorial N :=
      dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hlt, hqp⟩)
    have := (Nat.Coprime.coprime_dvd_left hqd hcop).eq_one_of_dvd hdiv
    exact hqp.one_lt.ne' this
  have hpow : (N + 1) ^ (2 * p + 1).primeFactorsList.length ≤ 2 * p + 1 := by
    calc (N + 1) ^ (2 * p + 1).primeFactorsList.length
        ≤ (2 * p + 1).primeFactorsList.prod := List.pow_length_le_prod _ _ hfac
      _ = 2 * p + 1 := Nat.prod_primeFactorsList hn0
  rw [ArithmeticFunction.cardFactors_apply] at hΩ
  have h8 : (N + 1) ^ 8 ≤ 2 * p + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans hpow
  have h8r : ((N + 1 : ℕ) : ℝ) ^ 8 ≤ 4 * x + 1 := by
    have : (N + 1) ^ 8 ≤ 4 * x + 1 := by omega
    exact_mod_cast this
  -- but `N + 1 > z` and `z^8 = x^{400/399} ⩾ 5x`
  have hzN : zReal x < ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hz8 : zReal x ^ 8 = (x : ℝ) * (x : ℝ) ^ (1 / 399 : ℝ) := by
    unfold zReal
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show (50 / 399 : ℝ) * ((8 : ℕ) : ℝ) = 1 + 1 / 399 by norm_num,
      Real.rpow_add hx0, Real.rpow_one]
  have h5 : (5 : ℝ) ≤ (x : ℝ) ^ (1 / 399 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_log (show (0 : ℝ) < 5 by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hz0 : 0 ≤ zReal x := zReal_nonneg x
  have hlt8 : zReal x ^ 8 < ((N + 1 : ℕ) : ℝ) ^ 8 := pow_lt_pow_left₀ hzN hz0 (by norm_num)
  rw [hz8] at hlt8
  nlinarith

end PsiQ2.ChenPositiveCount
