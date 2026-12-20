import PsiQ2.SophieGermain.DenominatorBounds

/-!
# Refined denominator bounds with exact local factors at 2 and 3

This file sharpens the elementary lower bound for the truncated Selberg
denominator by keeping the exact local factors of `sgH` at the primes 2 and 3
instead of passing through the lossy `τ(n)/n` comparison at those primes.
The recursion is exact: stripping a factor 2 contributes `1/2` and stripping a
factor 3 contributes `2/3` per factor, so the only analytic input needed is a
lower bound for the coprime-to-6 divisor sum `Σ τ(m)/m`.

Everything here is upper-bound sieve work: the only use of these estimates is
to bound π_SG(x) from above.
-/

noncomputable section

open Nat hiding log
open Finset Real

namespace PsiQ2

/-- Positive integers coprime to `6` up to `N`. -/
def sgCop6Upto (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n.Coprime 6)

/-- Coprimality with 6 in terms of residue classes: `n` is coprime to 6
exactly when `n % 6 ∈ {1, 5}`. -/
theorem coprime_six_iff_mod (n : ℕ) :
    n.Coprime 6 ↔ n % 6 = 1 ∨ n % 6 = 5 := by
  have hper : n.gcd 6 = (n % 6).gcd 6 := by
    rw [Nat.gcd_comm n 6, Nat.gcd_rec 6 n]
  rw [Nat.coprime_iff_gcd_eq_one, hper]
  have hlt : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6 <;> decide

/-- Chain terms `6j + 1` are coprime to `6`. -/
theorem coprime_six_chain_one (j : ℕ) : (6 * j + 1).Coprime 6 := by
  apply (coprime_six_iff_mod _).mpr
  left
  omega

/-- Chain terms `6j + 5` are coprime to `6`. -/
theorem coprime_six_chain_five (j : ℕ) : (6 * j + 5).Coprime 6 := by
  apply (coprime_six_iff_mod _).mpr
  right
  omega

/-- Elements of `sgCop6Upto` are positive. -/
theorem sgCop6Upto_pos {N n : ℕ} (hn : n ∈ sgCop6Upto N) : 1 ≤ n := by
  have := Finset.mem_filter.mp hn
  exact (Finset.mem_Icc.mp this.1).1

/-- Elements of `sgCop6Upto` are at most `N`. -/
theorem sgCop6Upto_le {N n : ℕ} (hn : n ∈ sgCop6Upto N) : n ≤ N := by
  have := Finset.mem_filter.mp hn
  exact (Finset.mem_Icc.mp this.1).2

/-- Elements of `sgCop6Upto` are coprime to `6`. -/
theorem sgCop6Upto_coprime {N n : ℕ} (hn : n ∈ sgCop6Upto N) : n.Coprime 6 :=
  (Finset.mem_filter.mp hn).2

/-- The two residue chains are disjoint. -/
theorem cop6_chains_disjoint (N : ℕ) :
    Disjoint
      ((Finset.range N).image (fun j => 6 * j + 1))
      ((Finset.range N).image (fun j => 6 * j + 5)) := by
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy
  simp only [Finset.mem_image, Finset.mem_range] at hx hy
  rcases hx with ⟨i, _, rfl⟩
  rcases hy with ⟨j, _, hj⟩
  omega

/-- Every chain `6j+1` element with `6j+1 ≤ N` lies in `sgCop6Upto N`. -/
theorem cop6_chain_one_subset (M : ℕ) :
    (Finset.range M).image (fun j => 6 * j + 1) ⊆ sgCop6Upto (6 * M) := by
  intro x hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨j, hj, rfl⟩
  simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · constructor
    · omega
    · omega
  · exact coprime_six_chain_one j

/-- Every chain `6j+5` element with `6j+5 ≤ N` lies in `sgCop6Upto N`. -/
theorem cop6_chain_five_subset (M : ℕ) :
    (Finset.range M).image (fun j => 6 * j + 5) ⊆ sgCop6Upto (6 * M + 5) := by
  intro x hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨j, hj, rfl⟩
  simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · constructor
    · omega
    · omega
  · exact coprime_six_chain_five j

/-- The step inequality for the harmonic telescoping with step `6`:
`(1/6)(log(b+6) - log b) ≤ 1/b`. -/
theorem sixth_log_step {b : ℝ} (hb : 0 < b) :
    (1 / 6 : ℝ) * (Real.log (b + 6) - Real.log b) ≤ 1 / b := by
  have hb6pos : 0 < b + 6 := by positivity
  have hlogdiff : Real.log (b + 6) - Real.log b = Real.log ((b + 6) / b) := by
    rw [Real.log_div hb6pos.ne' hb.ne']
  have hratio : (b + 6) / b = 1 + 6 / b := by
    field_simp [hb.ne']
  have hlogle : Real.log ((b + 6) / b) ≤ 6 / b := by
    rw [hratio]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 6 / b by positivity)
    linarith
  rw [hlogdiff]
  have hdiv : (6 : ℝ) / b = 6 * (1 / b) := by ring
  rw [hdiv] at hlogle
  nlinarith

/-- Telescoped harmonic bound for the tail of a step-6 chain starting at
index `i0`: summing `1/(6j+r)` for `j ∈ [i0, m)` is at least
`(1/6)(log(6m+r) - log(6i0+r))`. -/
theorem chain_tail_log_le_sum_inv (r i0 : ℕ) (hr : 1 ≤ r) (m : ℕ) (hm : i0 ≤ m) :
    (1 / 6 : ℝ) * (Real.log (6 * (m : ℝ) + r) - Real.log (6 * (i0 : ℝ) + r)) ≤
      ∑ j ∈ Finset.Ico i0 m, (1 : ℝ) / ((6 * j + r : ℕ) : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      refine le_trans ?_ (add_le_add ih le_rfl)
      have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
      have hb : 0 < 6 * (m : ℝ) + r := by positivity
      have hstep := sixth_log_step (b := 6 * (m : ℝ) + r) hb
      have hcast : ((6 * m + r : ℕ) : ℝ) = 6 * (m : ℝ) + r := by norm_num
      rw [hcast]
      have harg : 6 * ((m : ℝ) + 1) + r = (6 * (m : ℝ) + r) + 6 := by ring
      have hmcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
      rw [hmcast, harg]
      have hscaled : (1 / 6 : ℝ) *
          (Real.log ((6 * (m : ℝ) + r) + 6) - Real.log (6 * (m : ℝ) + r)) ≤
            1 / (6 * (m : ℝ) + r) := hstep
      linarith


/-- Exact decomposition of the coprime-to-6 range into its two residue
chains. -/
theorem sgCop6Upto_eq_images (N : ℕ) :
    sgCop6Upto N =
      (Finset.range ((N + 5) / 6)).image (fun j => 6 * j + 1) ∪
        (Finset.range ((N + 1) / 6)).image (fun j => 6 * j + 5) := by
  ext n
  simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
    Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    rcases h with ⟨⟨h1, hN⟩, hcop⟩
    have hmod := (coprime_six_iff_mod n).mp hcop
    rcases hmod with h1mod | h5mod
    · left
      exact ⟨n / 6, by omega, by omega⟩
    · right
      exact ⟨n / 6, by omega, by omega⟩
  · intro h
    rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · constructor
      · constructor
        · omega
        · omega
      · exact coprime_six_chain_one j
    · constructor
      · constructor
        · omega
        · omega
      · exact coprime_six_chain_five j

/-- The chain images are disjoint, so sums split over the two classes. -/
theorem cop6_chain_images_disjoint (M1 M2 : ℕ) :
    Disjoint
      ((Finset.range M1).image (fun j => 6 * j + 1))
      ((Finset.range M2).image (fun j => 6 * j + 5)) := by
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy
  simp only [Finset.mem_image, Finset.mem_range] at hx hy
  rcases hx with ⟨i, _, rfl⟩
  rcases hy with ⟨j, _, rfl⟩
  omega

/-- The harmonic sum over `sgCop6Upto` splits exactly into the two residue
chains. -/
theorem cop6_inv_sum_eq_chain_sums (N : ℕ) :
    (∑ a ∈ sgCop6Upto N, (1 : ℝ) / a) =
      (∑ j ∈ Finset.range ((N + 5) / 6), (1 : ℝ) / ((6 * j + 1 : ℕ) : ℝ)) +
        (∑ j ∈ Finset.range ((N + 1) / 6), (1 : ℝ) / ((6 * j + 5 : ℕ) : ℝ)) := by
  rw [sgCop6Upto_eq_images N, Finset.sum_union (cop6_chain_images_disjoint _ _)]
  congr 1
  · rw [Finset.sum_image]
    intro a _ b _ hab
    change 6 * a + 1 = 6 * b + 1 at hab
    omega
  · rw [Finset.sum_image]
    intro a _ b _ hab
    change 6 * a + 5 = 6 * b + 5 at hab
    omega

/-- Chain-length facts: the telescoped endpoints dominate `log(N + 1)`. -/
theorem six_mul_count_one_ge (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) ≤ 6 * (((N + 5) / 6 : ℕ) : ℝ) + 1 := by
  have h : N + 1 ≤ 6 * ((N + 5) / 6) + 1 := by omega
  have h2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
  rw [h2]
  exact_mod_cast h

theorem six_mul_count_five_ge (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) ≤ 6 * (((N + 1) / 6 : ℕ) : ℝ) + 5 := by
  have h : N + 1 ≤ 6 * ((N + 1) / 6) + 5 := by omega
  have h2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
  rw [h2]
  exact_mod_cast h


/-- Per-class harmonic chain lower bound with the first term kept exact:
for `1 ≤ m`,
`1/r + (1/6)(log(6m+r) - log(6+r)) ≤ Σ_{j<m} 1/(6j+r)`. -/
theorem cop6_chain_inv_ge (r : ℕ) (hr : 1 ≤ r) (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / r + (1 / 6 : ℝ) *
        (Real.log (6 * (m : ℝ) + r) - Real.log (6 + (r : ℝ))) ≤
      ∑ j ∈ Finset.range m, (1 : ℝ) / ((6 * j + r : ℕ) : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      rw [Finset.sum_range_succ]
      refine le_trans ?_ (add_le_add ih le_rfl)
      have hb : 0 < 6 * (m : ℝ) + r := by
        have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
        positivity
      have hstep := sixth_log_step (b := 6 * (m : ℝ) + r) hb
      have hcast : ((6 * m + r : ℕ) : ℝ) = 6 * (m : ℝ) + r := by norm_num
      rw [hcast]
      have hmcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
      rw [hmcast]
      have harg : 6 * ((m : ℝ) + 1) + r = (6 * (m : ℝ) + r) + 6 := by ring
      rw [harg]
      linarith


/-- Numerical fact used in the small-`N` cases: `log 5 ≤ 33/20`.
Proved from `log 2 < 0.6931471808` and the linear logarithm bound. -/
theorem log_five_le_thirtythree_twenty :
    Real.log 5 ≤ (33 / 20 : ℝ) := by
  have ht := Real.log_two_lt_d9
  have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    have heq : (5 : ℝ) / 4 - 1 = 1 / 4 := by norm_num
    rwa [heq] at h
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hmul : (5 : ℝ) = 4 * (5 / 4) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), h4,
      Real.log_pow]
    norm_num
  linarith

/-- Numerical fact: `log 7 + log 11 ≤ 9/2`, via `log 77 = log 64 + log(77/64)`
and the linear logarithm bound. -/
theorem log_seven_add_log_eleven_le :
    Real.log 7 + Real.log 11 ≤ (9 / 2 : ℝ) := by
  have ht := Real.log_two_lt_d9
  have h77 : Real.log 7 + Real.log 11 = Real.log 77 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlin : Real.log ((77 : ℝ) / 64) ≤ 13 / 64 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 77 / 64 by norm_num)
    have heq : (77 : ℝ) / 64 - 1 = 13 / 64 := by norm_num
    rwa [heq] at h
  have hexp : Real.log 77 = 6 * Real.log 2 + Real.log ((77 : ℝ) / 64) := by
    have h64 : (64 : ℝ) = 2 ^ 6 := by norm_num
    have hmul : (77 : ℝ) = 64 * (77 / 64) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), h64,
      Real.log_pow]
    norm_num
  linarith

/-- For `N < 5` the only coprime-to-6 integer up to `N` is `1`. -/
theorem sgCop6Upto_eq_singleton_of_lt_five {N : ℕ} (h1 : 1 ≤ N) (hN : N < 5) :
    sgCop6Upto N = {1} := by
  ext n
  simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · intro h
    rcases h with ⟨⟨hn1, hnN⟩, hcop⟩
    have hn4 : n ≤ 4 := by omega
    interval_cases n <;> first
      | rfl
      | (exfalso; revert hcop; decide)
  · intro h
    subst h
    constructor
    · exact ⟨le_refl 1, by omega⟩
    · decide

/-- The coprime-to-6 reciprocal sum lower bound, uniform in `N ≥ 1`, with
the first chain terms kept exact:
`(1/3)log(N+1) + 9/20 ≤ Σ 1/a`. -/
theorem third_log_succ_add_c_le_sum_inv_cop6 {N : ℕ} (hN : 1 ≤ N) :
    (1 / 3 : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) + (9 / 20 : ℝ) ≤
      ∑ a ∈ sgCop6Upto N, (1 : ℝ) / a := by
  by_cases hN5 : 5 ≤ N
  · have hm1 : 1 ≤ (N + 5) / 6 := by omega
    have hm5 : 1 ≤ (N + 1) / 6 := by omega
    have hsplit := cop6_inv_sum_eq_chain_sums N
    have hchain1 := cop6_chain_inv_ge 1 (by norm_num) ((N + 5) / 6) hm1
    have hchain5 := cop6_chain_inv_ge 5 (by norm_num) ((N + 1) / 6) hm5
    have hcast1 : ((N + 1 : ℕ) : ℝ) ≤ 6 * (((N + 5) / 6 : ℕ) : ℝ) + 1 :=
      six_mul_count_one_ge N
    have hcast5 : ((N + 1 : ℕ) : ℝ) ≤ 6 * (((N + 1) / 6 : ℕ) : ℝ) + 5 :=
      six_mul_count_five_ge N
    have hpos1 : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlog1 : Real.log ((N + 1 : ℕ) : ℝ) ≤
        Real.log (6 * (((N + 5) / 6 : ℕ) : ℝ) + 1) :=
      Real.log_le_log hpos1 hcast1
    have hlog5 : Real.log ((N + 1 : ℕ) : ℝ) ≤
        Real.log (6 * (((N + 1) / 6 : ℕ) : ℝ) + 5) :=
      Real.log_le_log hpos1 hcast5
    have hnum := log_seven_add_log_eleven_le
    rw [hsplit]
    linarith
  · have hN5' : N < 5 := by omega
    rw [sgCop6Upto_eq_singleton_of_lt_five hN hN5']
    have hlogle : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 5 := by
      apply Real.log_le_log
      · positivity
      · exact_mod_cast (by omega : N + 1 ≤ 5)
    have hnum := log_five_le_thirtythree_twenty
    have hsum : (∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / a) = 1 := by simp
    rw [hsum]
    linarith


/-- Positive-part logarithmic square for the step-6 telescope, divisor 12. -/
noncomputable def sgLogTelescopeF6 (R a : ℕ) : ℝ :=
  (max (Real.log ((R : ℝ) / (a : ℝ))) 0) ^ 2 / 12

/-- Step-6 telescoping step: the drop of F6 from `a` to `a+6` is at most
`log(R/a)/a`. Mirrors `log_div_ge_telescope_step` with divisor 12. -/
theorem log_div_ge_telescope_step6 {R a : ℕ} (ha : 1 ≤ a) (haR : a ≤ R) :
    sgLogTelescopeF6 R a - sgLogTelescopeF6 R (a + 6) ≤
      Real.log ((R : ℝ) / (a : ℝ)) / (a : ℝ) := by
  set x : ℝ := Real.log ((R : ℝ) / (a : ℝ))
  set δ : ℝ := Real.log (((a : ℝ) + 6) / (a : ℝ))
  have hapos : 0 < (a : ℝ) := by positivity
  have hRposNat : 0 < R := by omega
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast hRposNat
  have hRge : (a : ℝ) ≤ R := by exact_mod_cast haR
  have hratio1 : (1 : ℝ) ≤ (R : ℝ) / a := by
    rw [le_div_iff₀ hapos]
    simpa using hRge
  have hxnonneg : 0 ≤ x := Real.log_nonneg hratio1
  have hratiodelta1 : (1 : ℝ) < ((a : ℝ) + 6) / a := by
    rw [one_lt_div hapos]
    linarith
  have hδpos : 0 < δ := Real.log_pos hratiodelta1
  have hδle : δ ≤ 6 / (a : ℝ) := by
    have hlogle := Real.log_le_sub_one_of_pos
      (show 0 < ((a : ℝ) + 6) / (a : ℝ) by positivity)
    have hsub : ((a : ℝ) + 6) / (a : ℝ) - 1 = 6 / (a : ℝ) := by
      field_simp [ne_of_gt hapos]
      ring
    dsimp [δ]
    rwa [hsub] at hlogle
  have hcasta6 : (((a + 6 : ℕ) : ℝ)) = (a : ℝ) + 6 := by norm_num
  have hnext : Real.log ((R : ℝ) / (((a + 6 : ℕ) : ℝ))) = x - δ := by
    have ha6pos : 0 < ((a + 6 : ℕ) : ℝ) := by positivity
    rw [hcasta6]
    have hxexp : x = Real.log (R : ℝ) - Real.log (a : ℝ) := by
      dsimp [x]
      exact Real.log_div (ne_of_gt hRpos) (ne_of_gt hapos)
    have hδexp : δ = Real.log ((a : ℝ) + 6) - Real.log (a : ℝ) := by
      dsimp [δ]
      exact Real.log_div (by positivity : (a : ℝ) + 6 ≠ 0) (ne_of_gt hapos)
    rw [Real.log_div (ne_of_gt hRpos) (by positivity : (a : ℝ) + 6 ≠ 0)]
    rw [hxexp, hδexp]
    ring
  have hmaxa : max (Real.log ((R : ℝ) / (a : ℝ))) 0 = x :=
    max_eq_left hxnonneg
  unfold sgLogTelescopeF6
  rw [hmaxa]
  by_cases hxδ : δ ≤ x
  · have hmaxnext : max (Real.log ((R : ℝ) / (((a + 6 : ℕ) : ℝ)))) 0 = x - δ := by
      rw [hnext]
      exact max_eq_left (by linarith)
    rw [hmaxnext]
    have halg : x ^ 2 / 12 - (x - δ) ^ 2 / 12 = δ * x / 6 - δ ^ 2 / 12 := by ring
    rw [halg]
    have hfirst : δ * x / 6 - δ ^ 2 / 12 ≤ δ * x / 6 := by
      nlinarith [sq_nonneg δ]
    have hsecond : δ * x / 6 ≤ x / (a : ℝ) := by
      have hxsix : 0 ≤ x / 6 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hδle hxsix
      have hrewrite : (6 / (a : ℝ)) * (x / 6) = x / (a : ℝ) := by
        field_simp [ne_of_gt hapos]
      have hcomm : δ * x / 6 = δ * (x / 6) := by ring
      rw [hcomm]
      exact hrewrite ▸ hmul
    exact hfirst.trans hsecond
  · have hxlt : x < δ := lt_of_not_ge hxδ
    have hmaxnext : max (Real.log ((R : ℝ) / (((a + 6 : ℕ) : ℝ)))) 0 = 0 := by
      rw [hnext]
      exact max_eq_right (by linarith)
    rw [hmaxnext]
    simp
    have hxsqle : x ^ 2 ≤ x * δ := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hxlt) hxnonneg
      have hxx : x * x = x ^ 2 := by ring
      rwa [hxx] at hmul
    have hxδtw : x * δ / 12 ≤ x / (2 * (a : ℝ)) := by
      have hxtw : 0 ≤ x / 12 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hδle hxtw
      have hrewrite : (6 / (a : ℝ)) * (x / 12) = x / (2 * (a : ℝ)) := by
        field_simp [ne_of_gt hapos]
        ring
      have hcomm : x * δ / 12 = δ * (x / 12) := by ring
      rw [hcomm]
      exact hrewrite ▸ hmul
    have hhalfle : x / (2 * (a : ℝ)) ≤ x / (a : ℝ) := by
      have hposhalf : 0 < 2 * (a : ℝ) := by positivity
      have hlehalf : (a : ℝ) ≤ 2 * (a : ℝ) := by linarith
      exact div_le_div_of_nonneg_left hxnonneg hapos hlehalf
    calc
      x ^ 2 / 12 ≤ x * δ / 12 := by nlinarith
      _ ≤ x / (2 * (a : ℝ)) := hxδtw
      _ ≤ x / (a : ℝ) := hhalfle




/-- The logarithmically weighted coprime-to-6 sum. -/
noncomputable def sgCop6LogRatioSum (R : ℕ) : ℝ :=
  ∑ a ∈ sgCop6Upto R, Real.log ((R : ℝ) / (a : ℝ)) / (a : ℝ)

/-- The weighted coprime-to-6 sum splits exactly into the two residue
chains. -/
theorem cop6_weighted_sum_eq_chain_sums (R : ℕ) :
    sgCop6LogRatioSum R =
      (∑ j ∈ Finset.range ((R + 5) / 6),
        Real.log ((R : ℝ) / ((6 * j + 1 : ℕ) : ℝ)) / ((6 * j + 1 : ℕ) : ℝ)) +
        (∑ j ∈ Finset.range ((R + 1) / 6),
          Real.log ((R : ℝ) / ((6 * j + 5 : ℕ) : ℝ)) / ((6 * j + 5 : ℕ) : ℝ)) := by
  unfold sgCop6LogRatioSum
  rw [sgCop6Upto_eq_images R, Finset.sum_union (cop6_chain_images_disjoint _ _)]
  congr 1
  · rw [Finset.sum_image]
    intro a _ b _ hab
    change 6 * a + 1 = 6 * b + 1 at hab
    omega
  · rw [Finset.sum_image]
    intro a _ b _ hab
    change 6 * a + 5 = 6 * b + 5 at hab
    omega

/-- Telescoping identity over `range t`, the negative of mathlib's
`Finset.sum_range_sub`. -/
theorem sum_range_telescope_reverse (G : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, (G i - G (i + 1))) = G 0 - G t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Telescoped weighted lower bound for a step-6 chain segment: when the chain
elements `c + 6i` for `i < t` are at most `R` and `c + 6t` exceeds `R`, the
weighted segment sum is at least `sgLogTelescopeF6 R c`. -/
theorem cop6_chain_weighted_segment_ge {c t R : ℕ} (hc : 1 ≤ c)
    (hin : ∀ i < t, c + 6 * i ≤ R) (hend : R < c + 6 * t) :
    sgLogTelescopeF6 R c ≤
      ∑ i ∈ Finset.range t,
        Real.log ((R : ℝ) / ((c + 6 * i : ℕ) : ℝ)) / ((c + 6 * i : ℕ) : ℝ) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Finset.sum_range_zero]
    unfold sgLogTelescopeF6
    have hend0 : R < c := by simpa using hend
    have hdenpos : 0 < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hRltreal : (R : ℝ) < (c : ℝ) := by exact_mod_cast hend0
    have hratiole : (R : ℝ) / (c : ℝ) ≤ 1 := by
      rw [div_le_one hdenpos]
      exact le_of_lt hRltreal
    have hlogle : Real.log ((R : ℝ) / (c : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity) hratiole
    rw [max_eq_right hlogle]
    norm_num
  · have ht : 1 ≤ t := by omega
    have hpoint :
        (∑ i ∈ Finset.range t,
          (sgLogTelescopeF6 R (c + 6 * i) - sgLogTelescopeF6 R (c + 6 * (i + 1)))) ≤
          ∑ i ∈ Finset.range t,
            Real.log ((R : ℝ) / ((c + 6 * i : ℕ) : ℝ)) / ((c + 6 * i : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hilt : i < t := Finset.mem_range.mp hi
      have hiR : c + 6 * i ≤ R := hin i hilt
      have hia : 1 ≤ c + 6 * i := by omega
      have hstep := log_div_ge_telescope_step6 (R := R) (a := c + 6 * i) hia hiR
      have hsix : c + 6 * i + 6 = c + 6 * (i + 1) := by ring
      rwa [hsix] at hstep
    have htele := sum_range_telescope_reverse (fun i => sgLogTelescopeF6 R (c + 6 * i)) t
    rw [htele] at hpoint
    have hzero : c + 6 * 0 = c := by ring
    rw [hzero] at hpoint
    have hFend : sgLogTelescopeF6 R (c + 6 * t) = 0 := by
      unfold sgLogTelescopeF6
      have hdenpos : 0 < ((c + 6 * t : ℕ) : ℝ) := by positivity
      have hRltreal : (R : ℝ) < ((c + 6 * t : ℕ) : ℝ) := by exact_mod_cast hend
      have hratiole : (R : ℝ) / ((c + 6 * t : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hdenpos]
        exact le_of_lt hRltreal
      have hlogle : Real.log ((R : ℝ) / ((c + 6 * t : ℕ) : ℝ)) ≤ 0 :=
        Real.log_nonpos (by positivity) hratiole
      rw [max_eq_right hlogle]
      norm_num
    rw [hFend, sub_zero] at hpoint
    exact hpoint


/-- Per-chain weighted lower bound with exact head: for a chain `6j + r` with
exactly `m` terms up to `R` (so `6m + r` is the first term beyond `R`), the
weighted chain sum is at least `log(R/r)/r + maxpart²/12` at the tail start. -/
theorem cop6_chain_weighted_lower (r : ℕ) (hr : 1 ≤ r) (m R : ℕ) (hm : 1 ≤ m)
    (hin : ∀ j < m, 6 * j + r ≤ R) (hend : R < 6 * m + r) :
    Real.log ((R : ℝ) / (r : ℝ)) / (r : ℝ) +
        sgLogTelescopeF6 R (6 + r) ≤
      ∑ j ∈ Finset.range m,
        Real.log ((R : ℝ) / ((6 * j + r : ℕ) : ℝ)) / ((6 * j + r : ℕ) : ℝ) := by
  have hm' : m = (m - 1) + 1 := by omega
  rw [hm']
  rw [sum_range_head_add_shift]
  have hhead : Real.log ((R : ℝ) / ((6 * 0 + r : ℕ) : ℝ)) /
      ((6 * 0 + r : ℕ) : ℝ) = Real.log ((R : ℝ) / (r : ℝ)) / (r : ℝ) := by
    norm_num
  rw [hhead]
  have hseg := cop6_chain_weighted_segment_ge (c := 6 + r) (t := m - 1) (R := R)
    (by omega)
    (fun i hi => by
      have : 6 + r + 6 * i = 6 * (i + 1) + r := by ring
      rw [this]
      exact hin (i + 1) (by omega))
    (by
      have : 6 + r + 6 * (m - 1) = 6 * m + r := by omega
      rw [this]
      exact hend)
  have hterm : (∑ i ∈ Finset.range (m - 1),
      Real.log ((R : ℝ) / ((6 * (i + 1) + r : ℕ) : ℝ)) /
        ((6 * (i + 1) + r : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range (m - 1),
        Real.log ((R : ℝ) / ((6 + r + 6 * i : ℕ) : ℝ)) / ((6 + r + 6 * i : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (6 * (i + 1) + r : ℕ) = 6 + r + 6 * i := by ring
    rw [this]
  rw [hterm]
  linarith

/-- The weighted coprime-to-6 sum lower bound in closed form, valid for
`R ≥ 11`. -/
theorem cop6_weighted_lower {R : ℕ} (hR : 11 ≤ R) :
    (Real.log R) ^ 2 / 6 +
        (6 / 5 - (Real.log 7 + Real.log 11) / 6) * Real.log R +
        ((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 12 - Real.log 5 / 5 ≤
      sgCop6LogRatioSum R := by
  have hm1 : 1 ≤ (R + 5) / 6 := by omega
  have hm5 : 1 ≤ (R + 1) / 6 := by omega
  have hsplit := cop6_weighted_sum_eq_chain_sums R
  have hend1 : R < 6 * ((R + 5) / 6) + 1 := by omega
  have hend5 : R < 6 * ((R + 1) / 6) + 5 := by omega
  have hin1 : ∀ j < (R + 5) / 6, 6 * j + 1 ≤ R := fun j hj => by omega
  have hin5 : ∀ j < (R + 1) / 6, 6 * j + 5 ≤ R := fun j hj => by omega
  have hchain1 := cop6_chain_weighted_lower 1 (by norm_num) ((R + 5) / 6) R hm1 hin1 hend1
  have hchain5 := cop6_chain_weighted_lower 5 (by norm_num) ((R + 1) / 6) R hm5 hin5 hend5
  rw [hsplit]
  -- remove the max positive parts using R ≥ 11
  have h7le : (7 : ℝ) ≤ R := by exact_mod_cast (by omega : 7 ≤ R)
  have h11le : (11 : ℝ) ≤ R := by exact_mod_cast (by omega : 11 ≤ R)
  have hRpos : 0 < (R : ℝ) := by positivity
  have hmax7 : max (Real.log ((R : ℝ) / ((6 + 1 : ℕ) : ℝ))) 0 =
      Real.log ((R : ℝ) / 7) := by
    have hcast : ((6 + 1 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
    rw [hcast]
    have hratio1 : (1 : ℝ) ≤ (R : ℝ) / 7 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
      simpa using h7le
    exact max_eq_left (Real.log_nonneg hratio1)
  have hmax11 : max (Real.log ((R : ℝ) / ((6 + 5 : ℕ) : ℝ))) 0 =
      Real.log ((R : ℝ) / 11) := by
    have hcast : ((6 + 5 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
    rw [hcast]
    have hratio1 : (1 : ℝ) ≤ (R : ℝ) / 11 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 11)]
      simpa using h11le
    exact max_eq_left (Real.log_nonneg hratio1)
  unfold sgLogTelescopeF6 at hchain1 hchain5
  rw [hmax7] at hchain1
  rw [hmax11] at hchain5
  -- expand the logarithms of ratios
  have hlogR7 : Real.log ((R : ℝ) / 7) = Real.log R - Real.log 7 :=
    Real.log_div (ne_of_gt hRpos) (by norm_num)
  have hlogR11 : Real.log ((R : ℝ) / 11) = Real.log R - Real.log 11 :=
    Real.log_div (ne_of_gt hRpos) (by norm_num)
  have hlogR5 : Real.log ((R : ℝ) / 5) = Real.log R - Real.log 5 :=
    Real.log_div (ne_of_gt hRpos) (by norm_num)
  have hlogR1 : Real.log ((R : ℝ) / (1 : ℝ)) = Real.log R := by
    simp
  have h1eq : Real.log ((R : ℝ) / ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) = Real.log R := by
    norm_num
  have h5eq : Real.log ((R : ℝ) / ((5 : ℕ) : ℝ)) / ((5 : ℕ) : ℝ) =
      (Real.log R - Real.log 5) / 5 := by
    have hcast5 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
    rw [hcast5, hlogR5]
  rw [hlogR7] at hchain1
  rw [hlogR11] at hchain5
  rw [h1eq] at hchain1
  rw [h5eq] at hchain5
  -- pure algebra now
  have halg : ∀ L : ℝ, L ^ 2 / 6 +
        (6 / 5 - (Real.log 7 + Real.log 11) / 6) * L +
        ((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 12 - Real.log 5 / 5 =
      L + (L - Real.log 5) / 5 +
        (L - Real.log 7) ^ 2 / 12 + (L - Real.log 11) ^ 2 / 12 := by
    intro L
    ring
  rw [halg (Real.log R)]
  linarith


/-- Coprime-to-6 hyperbola pairs: pairs of coprime-to-6 positive integers
whose product is at most `R`. -/
def cop6HyperbolaPairs (R : ℕ) : Finset (ℕ × ℕ) :=
  ((sgCop6Upto R) ×ˢ (sgCop6Upto R)).filter fun p => p.1 * p.2 ≤ R

theorem mem_cop6HyperbolaPairs {R : ℕ} {p : ℕ × ℕ} :
    p ∈ cop6HyperbolaPairs R ↔
      p.1 ∈ sgCop6Upto R ∧ p.2 ∈ sgCop6Upto R ∧ p.1 * p.2 ≤ R := by
  unfold cop6HyperbolaPairs
  rw [Finset.mem_filter, Finset.mem_product]
  tauto

/-- Divisors of a coprime-to-6 integer are coprime to 6. -/
theorem coprime_six_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : n.Coprime 6) : d.Coprime 6 :=
  hn.coprime_dvd_left hd

/-- The coprime-to-6 hyperbola pairs are exactly the divisor antidiagonals of
coprime-to-6 integers up to `R`. -/
theorem cop6HyperbolaPairs_eq_biUnion_divisorsAntidiagonal (R : ℕ) :
    cop6HyperbolaPairs R =
      (sgCop6Upto R).biUnion (fun n => n.divisorsAntidiagonal) := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := mem_cop6HyperbolaPairs.mp hp
    rcases hp' with ⟨ha, hb, hprod⟩
    have hapos : 0 < p.1 := sgCop6Upto_pos ha
    have hbpos : 0 < p.2 := sgCop6Upto_pos hb
    have hacop : p.1.Coprime 6 := sgCop6Upto_coprime ha
    have hbcop : p.2.Coprime 6 := sgCop6Upto_coprime hb
    have hprodpos : 0 < p.1 * p.2 := Nat.mul_pos hapos hbpos
    have hprodcop : (p.1 * p.2).Coprime 6 := by
      have h1 : (6 : ℕ).Coprime p.1 := Nat.coprime_comm.mp hacop
      have h2 : (6 : ℕ).Coprime p.2 := Nat.coprime_comm.mp hbcop
      exact Nat.coprime_comm.mp (Nat.Coprime.mul_right h1 h2)
    have hnmem : p.1 * p.2 ∈ sgCop6Upto R := by
      simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hprodpos, hprod⟩, hprodcop⟩
    refine Finset.mem_biUnion.mpr ⟨p.1 * p.2, hnmem, ?_⟩
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ne_of_gt hprodpos⟩
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpanti⟩
    have hpdata := Nat.mem_divisorsAntidiagonal.mp hpanti
    have hprod : p.1 * p.2 = n := hpdata.1
    have hncop : n.Coprime 6 := sgCop6Upto_coprime hn
    have hnpos : 0 < n := sgCop6Upto_pos hn
    have hnle : n ≤ R := sgCop6Upto_le hn
    have hp1pos : 0 < p.1 := by
      rcases hpdata with ⟨hprod', hpne⟩
      by_contra hc
      have : p.1 = 0 := by omega
      rw [this] at hprod'
      simp at hprod'
      omega
    have hp2pos : 0 < p.2 := by
      rcases hpdata with ⟨hprod', hpne⟩
      by_contra hc
      have : p.2 = 0 := by omega
      rw [this] at hprod'
      simp at hprod'
      omega
    have hdvd1 : p.1 ∣ n := ⟨p.2, hprod.symm⟩
    have hdvd2 : p.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hprod.symm⟩
    have hcop1 : p.1.Coprime 6 := coprime_six_of_dvd hdvd1 hncop
    have hcop2 : p.2.Coprime 6 := coprime_six_of_dvd hdvd2 hncop
    have hp1le : p.1 ≤ n := Nat.le_of_dvd hnpos hdvd1
    have hp2le : p.2 ≤ n := Nat.le_of_dvd hnpos hdvd2
    refine mem_cop6HyperbolaPairs.mpr ⟨?_, ?_, ?_⟩
    · simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp1pos, hp1le.trans hnle⟩, hcop1⟩
    · simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp2pos, hp2le.trans hnle⟩, hcop2⟩
    · rw [hprod]
      exact hnle


/-- The coprime-to-6 hyperbola pair sum equals the coprime-to-6 divisor
sum, exactly. -/
theorem sum_cop6HyperbolaPairs_eq_sum_cop6_tau_div (R : ℕ) :
    (∑ p ∈ cop6HyperbolaPairs R, (1 : ℝ) / (p.1 * p.2)) =
      ∑ n ∈ sgCop6Upto R, (n.divisors.card : ℝ) / n := by
  classical
  have hpair : (↑(sgCop6Upto R) : Set ℕ).PairwiseDisjoint fun n => n.divisorsAntidiagonal := by
    intro m hm n hn hne
    exact disjoint_divisorsAntidiagonal_of_ne hne
  rw [cop6HyperbolaPairs_eq_biUnion_divisorsAntidiagonal]
  calc
    (∑ x ∈ (sgCop6Upto R).biUnion (fun n => n.divisorsAntidiagonal),
        (1 : ℝ) / (x.1 * x.2)) =
        ∑ n ∈ sgCop6Upto R,
          ∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) / (x.1 * x.2) :=
        Finset.sum_biUnion hpair
    _ = ∑ n ∈ sgCop6Upto R, (n.divisors.card : ℝ) / n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnpos : 0 < n := sgCop6Upto_pos hn
        exact sum_divisorsAntidiagonal_inv_mul_eq_card_div (ne_of_gt hnpos)

/-- Row conversion: coprime-to-6 `b` with `a * b ≤ R` are exactly the
coprime-to-6 integers up to `R / a`. -/
theorem filter_cop6Upto_mul_le_eq_cop6Upto_div {a R : ℕ} (ha : 0 < a) :
    (sgCop6Upto R).filter (fun b => a * b ≤ R) = sgCop6Upto (R / a) := by
  classical
  ext b
  constructor
  · intro hb
    have hb' := Finset.mem_filter.mp hb
    have hbmem := Finset.mem_filter.mp hb'.1
    have hbI := Finset.mem_Icc.mp hbmem.1
    have hbcop : b.Coprime 6 := hbmem.2
    have hdiv : b ≤ R / a := by
      have hba : b * a ≤ R := by
        rw [mul_comm]
        exact hb'.2
      exact (Nat.le_div_iff_mul_le ha).mpr hba
    simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hbI.1, hdiv⟩, hbcop⟩
  · intro hb
    have hbmem := Finset.mem_filter.mp hb
    have hbI := Finset.mem_Icc.mp hbmem.1
    have hbcop : b.Coprime 6 := hbmem.2
    have hleRdiv : b ≤ R / a := hbI.2
    have hmulba : b * a ≤ R := (Nat.le_div_iff_mul_le ha).mp hleRdiv
    have hmulab : a * b ≤ R := by rwa [mul_comm] at hmulba
    have hleR : b ≤ R := hleRdiv.trans (Nat.div_le_self R a)
    refine Finset.mem_filter.mpr ⟨?_, hmulab⟩
    simp only [sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hbI.1, hleR⟩, hbcop⟩

/-- Exact row rearrangement of the coprime-to-6 divisor sum. -/
theorem sum_cop6_tau_div_eq_sum_cop6_rows (R : ℕ) :
    (∑ n ∈ sgCop6Upto R, (n.divisors.card : ℝ) / n) =
      ∑ a ∈ sgCop6Upto R, (1 : ℝ) / a *
        (∑ b ∈ sgCop6Upto (R / a), (1 : ℝ) / b) := by
  classical
  rw [← sum_cop6HyperbolaPairs_eq_sum_cop6_tau_div R]
  unfold cop6HyperbolaPairs
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hapos : 0 < a := sgCop6Upto_pos ha
  rw [← filter_cop6Upto_mul_le_eq_cop6Upto_div (a := a) (R := R) hapos]
  rw [Finset.sum_filter]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hab : a * b ≤ R
  · simp [hab]
    rw [mul_comm]
  · simp [hab]


/-- The row rearrangement combined with the uniform coprime-to-6 harmonic
lower bound: the middle inequality of the divisor-sum estimate. -/
theorem third_log_ratio_add_c_mul_sum_inv_cop6_le_sum_cop6_tau_div (R : ℕ) :
    (1 / 3 : ℝ) * sgCop6LogRatioSum R +
        (9 / 20 : ℝ) * (∑ a ∈ sgCop6Upto R, (1 : ℝ) / a) ≤
      ∑ n ∈ sgCop6Upto R, (n.divisors.card : ℝ) / n := by
  classical
  rw [sum_cop6_tau_div_eq_sum_cop6_rows R]
  have hle :
      (∑ a ∈ sgCop6Upto R,
          (1 : ℝ) / a *
            ((1 / 3 : ℝ) * Real.log ((R : ℝ) / a) + (9 / 20 : ℝ))) ≤
        ∑ a ∈ sgCop6Upto R, (1 : ℝ) / a *
          (∑ b ∈ sgCop6Upto (R / a), (1 : ℝ) / b) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have hapos : 0 < a := sgCop6Upto_pos ha
    have haR : a ≤ R := sgCop6Upto_le ha
    have hqpos : 0 < R / a := Nat.div_pos haR hapos
    have hq1 : 1 ≤ R / a := hqpos
    have hstep1 := third_log_succ_add_c_le_sum_inv_cop6 (N := R / a) hq1
    have hlogle := log_real_div_le_log_nat_div_add_one (R := R) (a := a) (by omega : 0 < R) hapos
    have hinner :
        (1 / 3 : ℝ) * Real.log ((R : ℝ) / a) + (9 / 20 : ℝ) ≤
          ∑ b ∈ sgCop6Upto (R / a), (1 : ℝ) / b := by
      have hfirst :
          (1 / 3 : ℝ) * Real.log ((R : ℝ) / a) + (9 / 20 : ℝ) ≤
            (1 / 3 : ℝ) * Real.log (((R / a) + 1 : ℕ) : ℝ) + (9 / 20 : ℝ) := by
        nlinarith
      exact hfirst.trans hstep1
    have hcoefnonneg : 0 ≤ (1 : ℝ) / a := by positivity
    exact mul_le_mul_of_nonneg_left hinner hcoefnonneg
  have hexpand :
      (∑ a ∈ sgCop6Upto R,
          (1 : ℝ) / a *
            ((1 / 3 : ℝ) * Real.log ((R : ℝ) / a) + (9 / 20 : ℝ))) =
        (1 / 3 : ℝ) * sgCop6LogRatioSum R +
          (9 / 20 : ℝ) * (∑ a ∈ sgCop6Upto R, (1 : ℝ) / a) := by
    unfold sgCop6LogRatioSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    ring
  rw [hexpand] at hle
  exact hle

/-- The coprime-to-6 divisor sum lower bound with leading coefficient `1/18`,
valid for `R ≥ 11`. The linear coefficient and constant term keep the
logarithms of 5, 7 and 11 explicit. -/
theorem cop6TauSum_ge_log_sq_div_eighteen_add_linear {R : ℕ} (hR : 11 ≤ R) :
    (Real.log R) ^ 2 / 18 +
        ((2 / 5 - (Real.log 7 + Real.log 11) / 18 + 3 / 20 : ℝ)) * Real.log R +
        (((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 36 - Real.log 5 / 15 + 81 / 400) ≤
      ∑ n ∈ sgCop6Upto R, (n.divisors.card : ℝ) / n := by
  have hmid := third_log_ratio_add_c_mul_sum_inv_cop6_le_sum_cop6_tau_div R
  have hW := cop6_weighted_lower hR
  have hH := third_log_succ_add_c_le_sum_inv_cop6 (N := R) (by omega)
  have hRpos : 0 < (R : ℝ) := by positivity
  have hRleSucc : (R : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ R)
  have hlogRSucc : Real.log R ≤ Real.log ((R + 1 : ℕ) : ℝ) :=
    Real.log_le_log hRpos hRleSucc
  have halg : ∀ L : ℝ,
      (1 / 3 : ℝ) * (L ^ 2 / 6 + (6 / 5 - (Real.log 7 + Real.log 11) / 6) * L +
          ((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 12 - Real.log 5 / 5) +
        (9 / 20 : ℝ) * ((1 / 3 : ℝ) * L + (9 / 20 : ℝ)) =
      L ^ 2 / 18 +
        ((2 / 5 - (Real.log 7 + Real.log 11) / 18 + 3 / 20 : ℝ)) * L +
        (((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 36 - Real.log 5 / 15 + 81 / 400) := by
    intro L
    ring
  have hcomb :
      (1 / 3 : ℝ) * ((Real.log R) ^ 2 / 6 +
          (6 / 5 - (Real.log 7 + Real.log 11) / 6) * Real.log R +
          ((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 12 - Real.log 5 / 5) +
        (9 / 20 : ℝ) * ((1 / 3 : ℝ) * Real.log R + (9 / 20 : ℝ)) ≤
        ∑ n ∈ sgCop6Upto R, (n.divisors.card : ℝ) / n := by
    have hWc : (1 / 3 : ℝ) * ((Real.log R) ^ 2 / 6 +
          (6 / 5 - (Real.log 7 + Real.log 11) / 6) * Real.log R +
          ((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 12 - Real.log 5 / 5) ≤
        (1 / 3 : ℝ) * sgCop6LogRatioSum R := by
      nlinarith
    have hHc : (9 / 20 : ℝ) * ((1 / 3 : ℝ) * Real.log R + (9 / 20 : ℝ)) ≤
        (9 / 20 : ℝ) * (∑ a ∈ sgCop6Upto R, (1 : ℝ) / a) := by
      have h1 : (1 / 3 : ℝ) * Real.log R + (9 / 20 : ℝ) ≤
          ∑ a ∈ sgCop6Upto R, (1 : ℝ) / a := by
        have hsucc : (1 / 3 : ℝ) * Real.log ((R + 1 : ℕ) : ℝ) + (9 / 20 : ℝ) ≤
            ∑ a ∈ sgCop6Upto R, (1 : ℝ) / a := hH
        nlinarith
      nlinarith
    linarith
  rw [← halg (Real.log R)]
  exact hcomb


/-- `sgH` at the prime 3. -/
theorem sgH_three : sgH 3 = (2 / 3 : ℝ) := by
  have hp : Nat.Prime 3 := by norm_num
  have h := sgH_prime_pow (p := 3) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

/-- The coprime-to-6 `sgH` sum. -/
noncomputable def sgHCop6Sum (N : ℕ) : ℝ := ∑ n ∈ sgCop6Upto N, sgH n

/-- Elements of `sgCop6Upto` are odd. -/
theorem sgCop6Upto_odd {N n : ℕ} (hn : n ∈ sgCop6Upto N) : Odd n := by
  have hcop := sgCop6Upto_coprime hn
  have hmod := (coprime_six_iff_mod n).mp hcop
  rcases hmod with h1 | h5
  · exact ⟨3 * (n / 6), by omega⟩
  · exact ⟨3 * (n / 6) + 2, by omega⟩

/-- For odd `n`, coprimality with 6 is exactly indivisibility by 3. -/
theorem coprime_six_iff_not_three_dvd_of_odd {n : ℕ} (hodd : Odd n) :
    n.Coprime 6 ↔ ¬ 3 ∣ n := by
  have hc := coprime_six_iff_mod n
  constructor
  · intro hcop h3
    have h6 : 3 ∣ 6 := by norm_num
    have hgcd : 3 ∣ n.gcd 6 := Nat.dvd_gcd h3 h6
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hgcd
    norm_num at hgcd
  · intro h3
    rw [hc]
    rcases hodd with ⟨k, hk⟩
    have hmod6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 6
    · exfalso; apply h3; omega
    · exact Or.inl rfl
    · exfalso; omega
    · exfalso; apply h3; omega
    · exfalso; omega
    · exact Or.inr rfl

/-- The pointwise comparison `τ(n)/n ≤ sgH n` on coprime-to-6 integers. -/
theorem card_divisors_div_le_sgH_of_cop6 {n : ℕ} (hn : n.Coprime 6) (hnpos : n ≠ 0) :
    (n.divisors.card : ℝ) / n ≤ sgH n := by
  have hodd : Odd n := by
    have hmod := (coprime_six_iff_mod n).mp hn
    rcases hmod with h1 | h5
    · exact ⟨3 * (n / 6), by omega⟩
    · exact ⟨3 * (n / 6) + 2, by omega⟩
  exact card_divisors_div_le_sgH_of_odd hnpos hodd

/-- The coprime-to-6 `sgH` sum dominates the coprime-to-6 divisor sum. -/
theorem sum_cop6_tau_div_le_sgHCop6Sum (N : ℕ) :
    (∑ n ∈ sgCop6Upto N, (n.divisors.card : ℝ) / n) ≤ sgHCop6Sum N := by
  unfold sgHCop6Sum
  refine Finset.sum_le_sum fun n hn => ?_
  have hpos : 0 < n := sgCop6Upto_pos hn
  exact card_divisors_div_le_sgH_of_cop6 (sgCop6Upto_coprime hn) (ne_of_gt hpos)

/-- The coprime-to-6 part of the odd integers up to `N`. -/
theorem filter_oddUpto_not_three_dvd_eq_cop6Upto (N : ℕ) :
    (sgOddUpto N).filter (fun n => ¬ 3 ∣ n) = sgCop6Upto N := by
  classical
  ext n
  simp only [sgOddUpto, sgCop6Upto, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h
    rcases h with ⟨⟨⟨h1, hN⟩, hodd⟩, h3⟩
    exact ⟨⟨h1, hN⟩, (coprime_six_iff_not_three_dvd_of_odd hodd).mpr h3⟩
  · intro h
    rcases h with ⟨⟨h1, hN⟩, hcop⟩
    have hodd : Odd n := by
      have hmod := (coprime_six_iff_mod n).mp hcop
      rcases hmod with hh1 | hh5
      · exact ⟨3 * (n / 6), by omega⟩
      · exact ⟨3 * (n / 6) + 2, by omega⟩
    exact ⟨⟨⟨h1, hN⟩, hodd⟩, (coprime_six_iff_not_three_dvd_of_odd hodd).mp hcop⟩

/-- Odd multiples of 3 up to `N` are the image of the odd integers up to
`N / 3` under multiplication by 3. -/
theorem filter_oddUpto_three_dvd_eq_image (N : ℕ) :
    (sgOddUpto N).filter (fun n => 3 ∣ n) =
      (sgOddUpto (N / 3)).image (fun m => 3 * m) := by
  classical
  ext n
  simp only [sgOddUpto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro h
    rcases h with ⟨⟨⟨h1, hN⟩, hodd⟩, h3⟩
    rcases h3 with ⟨m, hm⟩
    have hmodd : Odd m := by
      have hprod : Odd (3 * m) := by rw [← hm]; exact hodd
      exact (Nat.odd_mul.mp hprod).2
    refine ⟨m, ⟨⟨⟨?_, ?_⟩, hmodd⟩, ?_⟩⟩
    · omega
    · have hle : 3 * m ≤ N := by omega
      have hle' : m * 3 ≤ N := by rw [mul_comm]; exact hle
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr hle' 
    · omega
  · intro h
    rcases h with ⟨m, ⟨⟨⟨hm1, hmN⟩, hmodd⟩, rfl⟩⟩
    have hle : 3 * m ≤ N := by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hmN
      omega
    have hodd3m : Odd (3 * m) := (show Odd 3 from ⟨1, rfl⟩).mul hmodd
    refine ⟨⟨⟨by omega, hle⟩, hodd3m⟩, ⟨m, rfl⟩⟩

/-- The exact strip-3 recursion: the odd `sgH` sum splits into the
coprime-to-6 part and `2/3` of the odd sum at `N / 3`. -/
theorem sgHOddSum_eq_cop6_add_two_thirds (N : ℕ) :
    sgHOddSum N = sgHCop6Sum N + (2 / 3 : ℝ) * sgHOddSum (N / 3) := by
  classical
  unfold sgHOddSum sgHCop6Sum
  have hsplit := Finset.sum_filter_add_sum_filter_not (sgOddUpto N)
    (fun n => 3 ∣ n) (fun n => sgH n)
  rw [filter_oddUpto_three_dvd_eq_image N] at hsplit
  rw [filter_oddUpto_not_three_dvd_eq_cop6Upto N] at hsplit
  have hinj : Set.InjOn (fun m => 3 * m) ↑(sgOddUpto (N / 3)) := by
    intro a ha b hb hab
    change 3 * a = 3 * b at hab
    omega
  rw [Finset.sum_image (f := fun n : ℕ => (sgH n : ℝ)) hinj] at hsplit
  have hscale : (∑ x ∈ sgOddUpto (N / 3), sgH (3 * x)) =
      (2 / 3 : ℝ) * ∑ x ∈ sgOddUpto (N / 3), sgH x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hm0 : m ≠ 0 := by omega
    rw [sgH_mul_of_ne_zero (m := 3) (n := m) (by norm_num : 3 ≠ 0) hm0, sgH_three]
  rw [hscale] at hsplit
  linarith


/-! ### Numeric logarithm bounds for the strip-3 induction -/

/-- Inverse-linear lower bound for the logarithm. -/
theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

/-- Upper bound for the near-one ratio `81/80`. -/
theorem log_eightyone_eighty_le : Real.log (81 / 80 : ℝ) ≤ 1 / 80 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 81 / 80 by norm_num)
  have heq : (81 : ℝ) / 80 - 1 = 1 / 80 := by norm_num
  rwa [heq] at h

/-- Lower bound for the near-one ratio `81/80`. -/
theorem one_eightyone_le_log_eightyone_eighty :
    (1 / 81 : ℝ) ≤ Real.log (81 / 80 : ℝ) := by
  have h := Real.self_sub_one_le_mul_log (x := (81 : ℝ) / 80) (by norm_num)
  have heq : (81 : ℝ) / 80 - 1 = 1 / 80 := by norm_num
  rw [heq] at h
  have hpos : (0 : ℝ) < 81 / 80 := by norm_num
  have h2 : (1 : ℝ) / 80 / (81 / 80) ≤ Real.log (81 / 80) := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact h
  have heq2 : (1 : ℝ) / 80 / (81 / 80) = 1 / 81 := by norm_num
  rwa [heq2] at h2

/-- Upper bound for the near-one ratio `49/48`. -/
theorem log_fortynine_fortyeight_le : Real.log (49 / 48 : ℝ) ≤ 1 / 48 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 49 / 48 by norm_num)
  have heq : (49 : ℝ) / 48 - 1 = 1 / 48 := by norm_num
  rwa [heq] at h

/-- Lower bound for the near-one ratio `49/48`. -/
theorem one_fortynine_le_log_fortynine_fortyeight :
    (1 / 49 : ℝ) ≤ Real.log (49 / 48 : ℝ) := by
  have h := Real.self_sub_one_le_mul_log (x := (49 : ℝ) / 48) (by norm_num)
  have heq : (49 : ℝ) / 48 - 1 = 1 / 48 := by norm_num
  rw [heq] at h
  have hpos : (0 : ℝ) < 49 / 48 := by norm_num
  have h2 : (1 : ℝ) / 48 / (49 / 48) ≤ Real.log (49 / 48) := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact h
  have heq2 : (1 : ℝ) / 48 / (49 / 48) = 1 / 49 := by norm_num
  rwa [heq2] at h2

/-- Upper bound for the near-one ratio `1331/1296`. -/
theorem log_1331_1296_le : Real.log (1331 / 1296 : ℝ) ≤ 35 / 1296 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1331 / 1296 by norm_num)
  have heq : (1331 : ℝ) / 1296 - 1 = 35 / 1296 := by norm_num
  rwa [heq] at h

/-- Lower bound for the near-one ratio `1331/1296`. -/
theorem thirtyfive_1331_le_log_1331_1296 :
    (35 / 1331 : ℝ) ≤ Real.log (1331 / 1296 : ℝ) := by
  have h := Real.self_sub_one_le_mul_log (x := (1331 : ℝ) / 1296) (by norm_num)
  have heq : (1331 : ℝ) / 1296 - 1 = 35 / 1296 := by norm_num
  rw [heq] at h
  have hpos : (0 : ℝ) < 1331 / 1296 := by norm_num
  have h2 : (35 : ℝ) / 1296 / (1331 / 1296) ≤ Real.log (1331 / 1296) := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact h
  have heq2 : (35 : ℝ) / 1296 / (1331 / 1296) = 35 / 1331 := by norm_num
  rwa [heq2] at h2

/-- Exact identity reducing `log 5` to `log 2`, `log 3` and a near-one ratio. -/
theorem log_five_eq_aux :
    Real.log 5 = 4 * Real.log 3 - 4 * Real.log 2 - Real.log (81 / 80 : ℝ) := by
  have h1 : Real.log 5 = Real.log 80 - Real.log 16 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log 80 = Real.log 81 + Real.log (80 / 81 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have h3 : Real.log 81 = 4 * Real.log 3 := by
    have hpow : (81 : ℝ) = 3 ^ 4 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have h4 : Real.log 16 = 4 * Real.log 2 := by
    have hpow : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have h5 : Real.log (80 / 81 : ℝ) = -Real.log (81 / 80 : ℝ) := by
    have hinv : (80 : ℝ) / 81 = (81 / 80)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
  linarith

/-- Exact identity reducing `log 7`. -/
theorem log_seven_eq_aux :
    Real.log 7 = (4 * Real.log 2 + Real.log 3 + Real.log (49 / 48 : ℝ)) / 2 := by
  have h1 : 2 * Real.log 7 = Real.log 49 := by
    have hpow : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have h2 : Real.log 49 = Real.log 48 + Real.log (49 / 48 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have h3 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
    have hpow : (48 : ℝ) = 2 ^ 4 * 3 := by norm_num
    rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  linarith

/-- Exact identity reducing `log 11`. -/
theorem log_eleven_eq_aux :
    Real.log 11 = (4 * Real.log 2 + 4 * Real.log 3 + Real.log (1331 / 1296 : ℝ)) / 3 := by
  have h1 : 3 * Real.log 11 = Real.log 1331 := by
    have hpow : (1331 : ℝ) = 11 ^ 3 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have h2 : Real.log 1331 = Real.log 1296 + Real.log (1331 / 1296 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have h3 : Real.log 1296 = 4 * Real.log 2 + 4 * Real.log 3 := by
    have hpow : (1296 : ℝ) = 6 ^ 4 := by norm_num
    rw [hpow, Real.log_pow]
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      have hmul : (6 : ℝ) = 2 * 3 := by norm_num
      rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
    rw [h6]
    ring
  linarith

/-- `log 5` to four correct decimals. -/
theorem log_five_lt_d4 : Real.log 5 < (1.6096 : ℝ) := by
  rw [log_five_eq_aux]
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h3g := Real.log_three_gt_d9
  have hr := one_eightyone_le_log_eightyone_eighty
  linarith

theorem log_five_gt_d4 : (1.6093 : ℝ) < Real.log 5 := by
  rw [log_five_eq_aux]
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h3g := Real.log_three_gt_d9
  have hr := log_eightyone_eighty_le
  linarith

/-- `log 7` to four correct decimals. -/
theorem log_seven_lt_d4 : Real.log 7 < (1.9461 : ℝ) := by
  rw [log_seven_eq_aux]
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h3g := Real.log_three_gt_d9
  have hr := log_fortynine_fortyeight_le
  linarith

theorem log_seven_gt_d4 : (1.9458 : ℝ) < Real.log 7 := by
  rw [log_seven_eq_aux]
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h3g := Real.log_three_gt_d9
  have hr := one_fortynine_le_log_fortynine_fortyeight
  linarith

/-- `log 11` to four correct decimals. -/
theorem log_eleven_lt_d4 : Real.log 11 < (2.3981 : ℝ) := by
  rw [log_eleven_eq_aux]
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h3g := Real.log_three_gt_d9
  have hr := log_1331_1296_le
  linarith

theorem log_eleven_gt_d4 : (2.3977 : ℝ) < Real.log 11 := by
  rw [log_eleven_eq_aux]
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h3g := Real.log_three_gt_d9
  have hr := thirtyfive_1331_le_log_1331_1296
  linarith

/-- `log (10/3)` to four correct decimals, using `log 10 = log 2 + log 5`. -/
theorem log_ten_thirds_eq : Real.log (10 / 3 : ℝ) =
    Real.log 2 + Real.log 5 - Real.log 3 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    have hmul : (10 : ℝ) = 2 * 5 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
  have hdiv : Real.log (10 / 3 : ℝ) = Real.log 10 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  linarith

theorem log_ten_thirds_lt_d4 : Real.log (10 / 3 : ℝ) < (1.2042 : ℝ) := by
  rw [log_ten_thirds_eq]
  have h2l := Real.log_two_lt_d9
  have h3g := Real.log_three_gt_d9
  have h5l := log_five_lt_d4
  linarith

theorem log_ten_thirds_gt_d4 : (1.2038 : ℝ) < Real.log (10 / 3 : ℝ) := by
  rw [log_ten_thirds_eq]
  have h2g := Real.log_two_gt_d9
  have h3l := Real.log_three_lt_d9
  have h5g := log_five_gt_d4
  linarith


/-! ### Small values of `sgH` and checkpoint sums for the base cases -/

theorem sgH_five : sgH 5 = (2 / 5 : ℝ) := by
  have hp : Nat.Prime 5 := by norm_num
  have h := sgH_prime_pow (p := 5) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem sgH_seven : sgH 7 = (2 / 7 : ℝ) := by
  have hp : Nat.Prime 7 := by norm_num
  have h := sgH_prime_pow (p := 7) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem sgH_eleven : sgH 11 = (2 / 11 : ℝ) := by
  have hp : Nat.Prime 11 := by norm_num
  have h := sgH_prime_pow (p := 11) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem sgH_thirteen : sgH 13 = (2 / 13 : ℝ) := by
  have hp : Nat.Prime 13 := by norm_num
  have h := sgH_prime_pow (p := 13) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem sgH_seventeen : sgH 17 = (2 / 17 : ℝ) := by
  have hp : Nat.Prime 17 := by norm_num
  have h := sgH_prime_pow (p := 17) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem sgH_nineteen : sgH 19 = (2 / 19 : ℝ) := by
  have hp : Nat.Prime 19 := by norm_num
  have h := sgH_prime_pow (p := 19) (k := 1) hp
  rw [pow_one] at h
  rw [h, sgNu_apply_prime hp]
  simp

theorem sgH_nine : sgH 9 = (4 / 9 : ℝ) := by
  have h := sgH_mul_of_ne_zero (m := 3) (n := 3) (by norm_num) (by norm_num)
  rw [sgH_three] at h
  have h9 : (9 : ℕ) = 3 * 3 := by norm_num
  rw [h9, h]
  norm_num

theorem sgH_fifteen : sgH 15 = (4 / 15 : ℝ) := by
  have h := sgH_mul_of_ne_zero (m := 3) (n := 5) (by norm_num) (by norm_num)
  rw [sgH_three, sgH_five] at h
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  rw [h15, h]
  norm_num

/-- The odd `sgH` sum up to 8. -/
theorem sgHOddSum_eight : sgHOddSum 8 = 1 + 2 / 3 + 2 / 5 + (2 / 7 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 8 = {1, 3, 5, 7} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven]
  norm_num

theorem sgOddUpto_seven_eq_eight : sgOddUpto 7 = sgOddUpto 8 := by decide

/-- The odd `sgH` sum up to 10. -/
theorem sgHOddSum_ten :
    sgHOddSum 10 = 1 + 2 / 3 + 2 / 5 + 2 / 7 + (4 / 9 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 10 = {1, 3, 5, 7, 9} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven, sgH_nine]
  norm_num

theorem sgOddUpto_nine_eq_ten : sgOddUpto 9 = sgOddUpto 10 := by decide

/-- The odd `sgH` sum up to 12. -/
theorem sgHOddSum_twelve :
    sgHOddSum 12 = 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + (2 / 11 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 12 = {1, 3, 5, 7, 9, 11} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven, sgH_nine, sgH_eleven]
  norm_num

theorem sgOddUpto_eleven_eq_twelve : sgOddUpto 11 = sgOddUpto 12 := by decide

/-- The odd `sgH` sum up to 14. -/
theorem sgHOddSum_fourteen :
    sgHOddSum 14 = 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + (2 / 13 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 14 = {1, 3, 5, 7, 9, 11, 13} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven, sgH_nine, sgH_eleven, sgH_thirteen]
  norm_num

theorem sgOddUpto_thirteen_eq_fourteen : sgOddUpto 13 = sgOddUpto 14 := by decide

/-- The odd `sgH` sum up to 16. -/
theorem sgHOddSum_sixteen :
    sgHOddSum 16 = 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + (4 / 15 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 16 = {1, 3, 5, 7, 9, 11, 13, 15} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven, sgH_nine, sgH_eleven, sgH_thirteen,
    sgH_fifteen]
  norm_num

theorem sgOddUpto_fifteen_eq_sixteen : sgOddUpto 15 = sgOddUpto 16 := by decide

/-- The odd `sgH` sum up to 18. -/
theorem sgHOddSum_eighteen :
    sgHOddSum 18 =
      1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + 4 / 15 + (2 / 17 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 18 = {1, 3, 5, 7, 9, 11, 13, 15, 17} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven, sgH_nine, sgH_eleven, sgH_thirteen,
    sgH_fifteen, sgH_seventeen]
  norm_num

theorem sgOddUpto_seventeen_eq_eighteen : sgOddUpto 17 = sgOddUpto 18 := by decide

/-- The odd `sgH` sum up to 20. -/
theorem sgHOddSum_twenty :
    sgHOddSum 20 =
      1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + 4 / 15 + 2 / 17 +
        (2 / 19 : ℝ) := by
  unfold sgHOddSum
  rw [show sgOddUpto 20 = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [sgH_one, sgH_three, sgH_five, sgH_seven, sgH_nine, sgH_eleven, sgH_thirteen,
    sgH_fifteen, sgH_seventeen, sgH_nineteen]
  norm_num

theorem sgOddUpto_nineteen_eq_twenty : sgOddUpto 19 = sgOddUpto 20 := by decide


/-! ### The strip-3 induction: refined lower bound for the odd `sgH` sum -/

/-- The strip-3 linear coefficient, exact-equality balanced against the
coprime-to-6 divisor sum closed form with shift `log(10/3)`. -/
noncomputable def strip3g1 : ℝ :=
  3 * (2 / 5 - (Real.log 7 + Real.log 11) / 18 + 3 / 20) - (2 / 3) * Real.log (10 / 3)

/-- The strip-3 constant coefficient. -/
noncomputable def strip3g0 : ℝ :=
  3 * (((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 36 - Real.log 5 / 15 + 81 / 400) +
    (Real.log (10 / 3)) ^ 2 / 3 - 2 * strip3g1 * Real.log (10 / 3)

/-- The exact strip-3 algebra identity: with the exact-equality coefficients,
`T(x) + (2/3)G(x - s) = G(x)` for the shift `s = log(10/3)`. -/
theorem strip3_step_algebra (x : ℝ) :
    x ^ 2 / 18 + (2 / 5 - (Real.log 7 + Real.log 11) / 18 + 3 / 20) * x +
        (((Real.log 7) ^ 2 + (Real.log 11) ^ 2) / 36 - Real.log 5 / 15 + 81 / 400) +
      (2 / 3) * ((x - Real.log (10 / 3)) ^ 2 / 6 + strip3g1 * (x - Real.log (10 / 3)) + strip3g0) =
    x ^ 2 / 6 + strip3g1 * x + strip3g0 := by
  simp only [strip3g0, strip3g1]
  ring

/-- The conversion factorization: the difference of `G` at two arguments
factors through the difference of the arguments. -/
theorem strip3_conv_factor (y x : ℝ) :
    (y ^ 2 / 6 + strip3g1 * y + strip3g0) -
        ((x - Real.log (10 / 3)) ^ 2 / 6 + strip3g1 * (x - Real.log (10 / 3)) + strip3g0) =
      (y - (x - Real.log (10 / 3))) * ((y + (x - Real.log (10 / 3))) / 6 + strip3g1) := by
  ring

/-- Positivity of the strip-3 linear coefficient. -/
theorem strip3g1_pos : (0 : ℝ) < strip3g1 := by
  unfold strip3g1
  have h7 := log_seven_lt_d4
  have h11 := log_eleven_lt_d4
  have hs := log_ten_thirds_lt_d4
  linarith

/-- The strip-3 linear coefficient to four decimals, lower. -/
theorem strip3g1_gt : (0.1231 : ℝ) < strip3g1 := by
  unfold strip3g1
  have h7 := log_seven_lt_d4
  have h11 := log_eleven_lt_d4
  have hs := log_ten_thirds_lt_d4
  linarith

/-- The strip-3 linear coefficient to four decimals, upper. -/
theorem strip3g1_lt : strip3g1 < (0.1236 : ℝ) := by
  unfold strip3g1
  have h7 := log_seven_gt_d4
  have h11 := log_eleven_gt_d4
  have hs := log_ten_thirds_gt_d4
  linarith

/-- Upper decimal bound on the strip-3 constant. -/
theorem strip3g0_lt : strip3g0 < (1.2675 : ℝ) := by
  have hg1l := strip3g1_gt
  have hg1u := strip3g1_lt
  have hg1pos := strip3g1_pos
  have hs_l := log_ten_thirds_gt_d4
  have hs_u := log_ten_thirds_lt_d4
  have hs_pos : 0 < Real.log (10 / 3 : ℝ) := by linarith
  have h7u := log_seven_lt_d4
  have h7l := log_seven_gt_d4
  have h11u := log_eleven_lt_d4
  have h11l := log_eleven_gt_d4
  have h5l := log_five_gt_d4
  unfold strip3g0
  have hs2 : (Real.log (10 / 3 : ℝ)) ^ 2 ≤ (1.2042 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (le_of_lt hs_pos) (le_of_lt hs_u) 2
    simpa using h
  have h72 : (Real.log 7) ^ 2 ≤ (1.9461 : ℝ) ^ 2 := by
    have hpos : 0 ≤ Real.log 7 := le_of_lt (by linarith : (0:ℝ) < Real.log 7)
    have h := pow_le_pow_left₀ hpos (le_of_lt h7u) 2
    simpa using h
  have h112 : (Real.log 11) ^ 2 ≤ (2.3981 : ℝ) ^ 2 := by
    have hpos : 0 ≤ Real.log 11 := le_of_lt (by linarith : (0:ℝ) < Real.log 11)
    have h := pow_le_pow_left₀ hpos (le_of_lt h11u) 2
    simpa using h
  have hgs : 2 * strip3g1 * Real.log (10 / 3 : ℝ) ≥ 2 * 0.1231 * 1.2038 := by
    have h1 : 0 ≤ Real.log (10 / 3 : ℝ) := le_of_lt hs_pos
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hg1l) h1
    have h3 : (0:ℝ) ≤ 2 := by norm_num
    nlinarith [h2]
  nlinarith [hs2, h72, h112, hgs]

/-- Monotonicity of the closed form `G` on positive integers. -/
theorem strip3G_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Real.log a) ^ 2 / 6 + strip3g1 * (Real.log a) + strip3g0 ≤
      (Real.log b) ^ 2 / 6 + strip3g1 * (Real.log b) + strip3g0 := by
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by
    exact_mod_cast le_trans ha hab)
  have hmono : Real.log a ≤ Real.log b := by
    have h1 : 0 < a := by omega
    have hapos' : (0 : ℝ) < a := by exact_mod_cast h1
    exact Real.log_le_log hapos' (by exact_mod_cast hab)
  have hf1 : 0 ≤ Real.log b - Real.log a := by linarith
  have hg1pos := strip3g1_pos
  have hf2 : 0 ≤ (Real.log b + Real.log a) / 6 + strip3g1 := by linarith
  have hdiff :
      ((Real.log b) ^ 2 / 6 + strip3g1 * (Real.log b) + strip3g0) -
          ((Real.log a) ^ 2 / 6 + strip3g1 * (Real.log a) + strip3g0) =
        (Real.log b - Real.log a) * ((Real.log b + Real.log a) / 6 + strip3g1) := by
    ring
  have hprod := mul_nonneg hf1 hf2
  linarith

/-- Checkpoint numeric fact at `N = 8` for the strip-3 base cases. -/
theorem strip3_base_eight :
    (Real.log 8) ^ 2 / 6 + strip3g1 * (Real.log 8) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + (2 / 7 : ℝ) := by
  have hdec : Real.log 8 = 3 * Real.log 2 := by
    have hpow : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have hu : Real.log 8 ≤ 2.0795 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    linarith
  have hxnn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 8) ^ 2 ≤ (2.0795 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 8 ≤ (0.1236 : ℝ) * 2.0795 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.0795 : ℝ) ^ 2 / 6 + 0.1236 * 2.0795 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + (2 / 7 : ℝ) := by norm_num
  linarith

/-- Checkpoint numeric fact at `N = 10` for the strip-3 base cases. -/
theorem strip3_base_ten :
    (Real.log 10) ^ 2 / 6 + strip3g1 * (Real.log 10) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + (4 / 9 : ℝ) := by
  have hdec : Real.log 10 = Real.log 2 + Real.log 5 := by
    have hmul : (10 : ℝ) = 2 * 5 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
  have hu : Real.log 10 ≤ 2.3028 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    have h5 := log_five_lt_d4
    linarith
  have hxnn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 10) ^ 2 ≤ (2.3028 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 10 ≤ (0.1236 : ℝ) * 2.3028 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.3028 : ℝ) ^ 2 / 6 + 0.1236 * 2.3028 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + (4 / 9 : ℝ) := by norm_num
  linarith

/-- Checkpoint numeric fact at `N = 12` for the strip-3 base cases. -/
theorem strip3_base_twelve :
    (Real.log 12) ^ 2 / 6 + strip3g1 * (Real.log 12) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + (2 / 11 : ℝ) := by
  have hdec : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have hpow : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hu : Real.log 12 ≤ 2.4850 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_three_lt_d9
    linarith
  have hxnn : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 12) ^ 2 ≤ (2.4850 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 12 ≤ (0.1236 : ℝ) * 2.4850 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.4850 : ℝ) ^ 2 / 6 + 0.1236 * 2.4850 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + (2 / 11 : ℝ) := by norm_num
  linarith

/-- Checkpoint numeric fact at `N = 14` for the strip-3 base cases. -/
theorem strip3_base_fourteen :
    (Real.log 14) ^ 2 / 6 + strip3g1 * (Real.log 14) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + (2 / 13 : ℝ) := by
  have hdec : Real.log 14 = Real.log 2 + Real.log 7 := by
    have hmul : (14 : ℝ) = 2 * 7 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
  have hu : Real.log 14 ≤ 2.6393 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    have h7 := log_seven_lt_d4
    linarith
  have hxnn : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 14) ^ 2 ≤ (2.6393 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 14 ≤ (0.1236 : ℝ) * 2.6393 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.6393 : ℝ) ^ 2 / 6 + 0.1236 * 2.6393 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + (2 / 13 : ℝ) := by norm_num
  linarith

/-- Checkpoint numeric fact at `N = 16` for the strip-3 base cases. -/
theorem strip3_base_sixteen :
    (Real.log 16) ^ 2 / 6 + strip3g1 * (Real.log 16) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + (4 / 15 : ℝ) := by
  have hdec : Real.log 16 = 4 * Real.log 2 := by
    have hpow : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have hu : Real.log 16 ≤ 2.7726 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    linarith
  have hxnn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 16) ^ 2 ≤ (2.7726 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 16 ≤ (0.1236 : ℝ) * 2.7726 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.7726 : ℝ) ^ 2 / 6 + 0.1236 * 2.7726 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + (4 / 15 : ℝ) := by norm_num
  linarith

/-- Checkpoint numeric fact at `N = 18` for the strip-3 base cases. -/
theorem strip3_base_eighteen :
    (Real.log 18) ^ 2 / 6 + strip3g1 * (Real.log 18) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + 4 / 15 + (2 / 17 : ℝ) := by
  have hdec : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    have hpow : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
    rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hu : Real.log 18 ≤ 2.8904 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_three_lt_d9
    linarith
  have hxnn : 0 ≤ Real.log 18 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 18) ^ 2 ≤ (2.8904 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 18 ≤ (0.1236 : ℝ) * 2.8904 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.8904 : ℝ) ^ 2 / 6 + 0.1236 * 2.8904 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + 4 / 15 + (2 / 17 : ℝ) := by norm_num
  linarith

/-- Checkpoint numeric fact at `N = 20` for the strip-3 base cases. -/
theorem strip3_base_twenty :
    (Real.log 20) ^ 2 / 6 + strip3g1 * (Real.log 20) + strip3g0 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + 4 / 15 + 2 / 17 + (2 / 19 : ℝ) := by
  have hdec : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    have hpow : (20 : ℝ) = 2 ^ 2 * 5 := by norm_num
    rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hu : Real.log 20 ≤ 2.9959 := by
    rw [hdec]
    have h2 := Real.log_two_lt_d9
    have h5 := log_five_lt_d4
    linarith
  have hxnn : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hg1u := strip3g1_lt
  have hg0u := strip3g0_lt
  have hx2 : (Real.log 20) ^ 2 ≤ (2.9959 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hu 2
  have hgx : strip3g1 * Real.log 20 ≤ (0.1236 : ℝ) * 2.9959 := by
    have h1 : (0:ℝ) ≤ 0.1236 := by norm_num
    exact mul_le_mul (le_of_lt hg1u) hu hxnn h1
  have hfin : (2.9959 : ℝ) ^ 2 / 6 + 0.1236 * 2.9959 + 1.2675 ≤ 1 + 2 / 3 + 2 / 5 + 2 / 7 + 4 / 9 + 2 / 11 + 2 / 13 + 4 / 15 + 2 / 17 + (2 / 19 : ℝ) := by norm_num
  linarith

/-- The refined lower bound for the odd `sgH` sum: leading coefficient `1/6`
in `(log N)^2`, valid for all `N ≥ 7`. The proof is a strong induction using
the exact strip-3 recursion; the algebra is an exact identity with shift
`log(10/3)`, and the cases `7 ≤ N ≤ 20` are the checkpoint base cases. -/
theorem sgHOddSum_ge_log_sq_div_six_add_linear : ∀ N : ℕ, 7 ≤ N →
    (Real.log N) ^ 2 / 6 + strip3g1 * (Real.log N) + strip3g0 ≤ sgHOddSum N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases hsmall : N < 21
    · interval_cases N
      · have h1 := strip3G_mono (a := 7) (b := 8) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 7 = sgHOddSum 8 := by
          unfold sgHOddSum
          rw [sgOddUpto_seven_eq_eight]
        rw [h3, sgHOddSum_eight]
        exact h1.trans strip3_base_eight
      · rw [sgHOddSum_eight]
        exact strip3_base_eight
      · have h1 := strip3G_mono (a := 9) (b := 10) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 9 = sgHOddSum 10 := by
          unfold sgHOddSum
          rw [sgOddUpto_nine_eq_ten]
        rw [h3, sgHOddSum_ten]
        exact h1.trans strip3_base_ten
      · rw [sgHOddSum_ten]
        exact strip3_base_ten
      · have h1 := strip3G_mono (a := 11) (b := 12) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 11 = sgHOddSum 12 := by
          unfold sgHOddSum
          rw [sgOddUpto_eleven_eq_twelve]
        rw [h3, sgHOddSum_twelve]
        exact h1.trans strip3_base_twelve
      · rw [sgHOddSum_twelve]
        exact strip3_base_twelve
      · have h1 := strip3G_mono (a := 13) (b := 14) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 13 = sgHOddSum 14 := by
          unfold sgHOddSum
          rw [sgOddUpto_thirteen_eq_fourteen]
        rw [h3, sgHOddSum_fourteen]
        exact h1.trans strip3_base_fourteen
      · rw [sgHOddSum_fourteen]
        exact strip3_base_fourteen
      · have h1 := strip3G_mono (a := 15) (b := 16) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 15 = sgHOddSum 16 := by
          unfold sgHOddSum
          rw [sgOddUpto_fifteen_eq_sixteen]
        rw [h3, sgHOddSum_sixteen]
        exact h1.trans strip3_base_sixteen
      · rw [sgHOddSum_sixteen]
        exact strip3_base_sixteen
      · have h1 := strip3G_mono (a := 17) (b := 18) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 17 = sgHOddSum 18 := by
          unfold sgHOddSum
          rw [sgOddUpto_seventeen_eq_eighteen]
        rw [h3, sgHOddSum_eighteen]
        exact h1.trans strip3_base_eighteen
      · rw [sgHOddSum_eighteen]
        exact strip3_base_eighteen
      · have h1 := strip3G_mono (a := 19) (b := 20) (by norm_num) (by norm_num)
        have h3 : sgHOddSum 19 = sgHOddSum 20 := by
          unfold sgHOddSum
          rw [sgOddUpto_nineteen_eq_twenty]
        rw [h3, sgHOddSum_twenty]
        exact h1.trans strip3_base_twenty
      · rw [sgHOddSum_twenty]
        exact strip3_base_twenty
    · have hbig : 21 ≤ N := by omega
      have hMlt : N / 3 < N := by omega
      have hM7 : 7 ≤ N / 3 := by omega
      have ihM := ih (N / 3) hMlt hM7
      have hrec := sgHOddSum_eq_cop6_add_two_thirds N
      have hN11 : 11 ≤ N := by omega
      have hT := cop6TauSum_ge_log_sq_div_eighteen_add_linear hN11
      have hTchain := sum_cop6_tau_div_le_sgHCop6Sum N
      have hdiv : 3 * N ≤ 10 * (N / 3) := by omega
      have hcast : (3 : ℝ) / 10 * N ≤ ((N / 3 : ℕ) : ℝ) := by
        have h1 : (3 : ℝ) * N ≤ 10 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hdiv
        linarith
      have hposM : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by
        have h1 : 0 < N / 3 := by omega
        exact_mod_cast h1
      have hconv1 : Real.log ((3 / 10 : ℝ) * N) ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hpos_arg : (0 : ℝ) < (3 / 10 : ℝ) * N := by positivity
        exact Real.log_le_log hpos_arg hcast
      have hconv2 : Real.log ((3 / 10 : ℝ) * N) = Real.log N - Real.log (10 / 3 : ℝ) := by
        have hposN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have h1 : Real.log ((3 / 10 : ℝ) * N) = Real.log (3 / 10 : ℝ) + Real.log N := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hposN)]
        have h2 : Real.log (3 / 10 : ℝ) = -Real.log (10 / 3 : ℝ) := by
          have hi : (3 : ℝ) / 10 = ((10 / 3 : ℝ))⁻¹ := by norm_num
          rw [hi, Real.log_inv]
        linarith
      have hyge : Real.log N - Real.log (10 / 3 : ℝ) ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
        linarith [hconv1, hconv2]
      have hxge : Real.log 21 ≤ Real.log N := by
        have hle : (21 : ℝ) ≤ N := by exact_mod_cast hbig
        exact Real.log_le_log (by norm_num) hle
      have hlog21 : Real.log 21 = Real.log 3 + Real.log 7 := by
        have hmul : (21 : ℝ) = 3 * 7 := by norm_num
        rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
      have hsu := log_ten_thirds_lt_d4
      have hg1 := strip3g1_gt
      have hl3 := Real.log_three_gt_d9
      have hl7 := log_seven_gt_d4
      have hf2 : (0 : ℝ) ≤ (Real.log ((N / 3 : ℕ) : ℝ) + (Real.log N - Real.log (10 / 3 : ℝ))) / 6 + strip3g1 := by
        nlinarith [hyge, hxge, hlog21, hl3, hl7, hsu, hg1]
      have hf1 : (0 : ℝ) ≤ Real.log ((N / 3 : ℕ) : ℝ) - (Real.log N - Real.log (10 / 3 : ℝ)) := by
        linarith
      have hconv := strip3_conv_factor (Real.log ((N / 3 : ℕ) : ℝ)) (Real.log N)
      have hprod := mul_nonneg hf1 hf2
      have halg := strip3_step_algebra (Real.log N)
      rw [hrec]
      linarith

/-! ### The refined dyadic induction -/

/-- The strip-2 linear coefficient. -/
noncomputable def strip2f1 : ℝ := 2 * (strip3g1 - (1 / 3) * Real.log 2)

/-- The strip-2 constant coefficient. -/
noncomputable def strip2f0 : ℝ :=
  2 * strip3g0 + (1 / 3) * (Real.log 2) ^ 2 - strip2f1 * Real.log 2

/-- The exact strip-2 algebra identity: `G(x) + (1/2)F(x - log 2) = F(x)`. -/
theorem strip2_step_algebra (x : ℝ) :
    x ^ 2 / 6 + strip3g1 * x + strip3g0 +
        (1 / 2) * ((x - Real.log 2) ^ 2 / 3 + strip2f1 * (x - Real.log 2) + strip2f0) =
      x ^ 2 / 3 + strip2f1 * x + strip2f0 := by
  simp only [strip2f0, strip2f1]
  ring

/-- Lower decimal bound for the strip-2 linear coefficient. -/
theorem strip2f1_gt : (-0.2160 : ℝ) < strip2f1 := by
  have hg1 := strip3g1_gt
  have h2 := Real.log_two_lt_d9
  unfold strip2f1
  linarith

/-- Upper decimal bound for the strip-2 linear coefficient. -/
theorem strip2f1_lt : strip2f1 < (-0.2148 : ℝ) := by
  have hg1 := strip3g1_lt
  have h2 := Real.log_two_gt_d9
  unfold strip2f1
  linarith

/-- Lower decimal bound on the strip-3 constant. -/
theorem strip3g0_gt : (1.2655 : ℝ) < strip3g0 := by
  have hg1l := strip3g1_gt
  have hg1u := strip3g1_lt
  have hg1pos := strip3g1_pos
  have hs_l := log_ten_thirds_gt_d4
  have hs_u := log_ten_thirds_lt_d4
  have hs_pos : 0 < Real.log (10 / 3 : ℝ) := by linarith
  have h7u := log_seven_lt_d4
  have h7l := log_seven_gt_d4
  have h11u := log_eleven_lt_d4
  have h11l := log_eleven_gt_d4
  have h5u := log_five_lt_d4
  unfold strip3g0
  have hs2l : (1.2038 : ℝ) ^ 2 ≤ (Real.log (10 / 3 : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.2038) (le_of_lt hs_l) 2
    simpa using h
  have h72l : (1.9458 : ℝ) ^ 2 ≤ (Real.log 7) ^ 2 := by
    have hpos : 0 ≤ Real.log 7 := le_of_lt (by linarith : (0:ℝ) < Real.log 7)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.9458) (le_of_lt h7l) 2
    simpa using h
  have h112l : (2.3977 : ℝ) ^ 2 ≤ (Real.log 11) ^ 2 := by
    have hpos : 0 ≤ Real.log 11 := le_of_lt (by linarith : (0:ℝ) < Real.log 11)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.3977) (le_of_lt h11l) 2
    simpa using h
  have hgs : 2 * strip3g1 * Real.log (10 / 3 : ℝ) ≤ 2 * 0.1236 * 1.2042 := by
    have h1 : 0 ≤ Real.log (10 / 3 : ℝ) := le_of_lt hs_pos
    nlinarith [mul_le_mul_of_nonneg_right (le_of_lt hg1u) h1]
  nlinarith [hs2l, h72l, h112l, hgs]

/-- Upper decimal bound on the strip-2 constant. -/
theorem strip2f0_lt : strip2f0 < (2.8449 : ℝ) := by
  have hg0u := strip3g0_lt
  have hf1l := strip2f1_gt
  have h2l := Real.log_two_lt_d9
  have h2g := Real.log_two_gt_d9
  have h2pos : 0 < Real.log 2 := by linarith
  unfold strip2f0
  have hsq : (Real.log 2) ^ 2 ≤ (0.6931471808 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (le_of_lt h2pos) (le_of_lt h2l) 2
    simpa using h
  have hprod : -strip2f1 * Real.log 2 ≤ 0.2160 * 0.6931471808 := by
    have hf1neg : 0 ≤ -strip2f1 := by
      have hf1u := strip2f1_lt
      linarith
    have h1 : -strip2f1 ≤ 0.2160 := by linarith
    have h2nn : 0 ≤ Real.log 2 := le_of_lt h2pos
    exact mul_le_mul h1 (le_of_lt h2l) h2nn (by norm_num)
  nlinarith [hsq, hprod]

/-- The `sgH` sum up to 4. -/
theorem sgHIccSum_four : sgHIccSum 4 = (29 / 12 : ℝ) := by
  unfold sgHIccSum
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h4 : sgH 4 = (1 / 4 : ℝ) := by
    have h := sgH_mul_of_ne_zero (m := 2) (n := 2) (by norm_num) (by norm_num)
    rw [sgH_two] at h
    have h4e : (4 : ℕ) = 2 * 2 := by norm_num
    rw [h4e, h]
    norm_num
  rw [sgH_one, sgH_two, sgH_three, h4]
  norm_num

/-- The refined dyadic lower bound for the full `sgH` sum at powers of two,
with leading coefficient `1/3` and the geometrically decaying correction. -/
theorem sgHIccSum_two_pow_ge_refined : ∀ k : ℕ, 2 ≤ k →
    (((k : ℝ) * Real.log 2) ^ 2 / 3 + strip2f1 * ((k : ℝ) * Real.log 2) + strip2f0) -
        4 * (1 / 2 : ℝ) ^ k ≤
      sgHIccSum (2 ^ k) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    by_cases hk2 : k + 1 = 2
    · -- base case k + 1 = 2
      have hk1val : k = 1 := by omega
      subst hk1val
      have hs : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
      rw [hs, sgHIccSum_four]
      have hf1l := strip2f1_gt
      have hf1u := strip2f1_lt
      have hf0u := strip2f0_lt
      have h2l := Real.log_two_lt_d9
      have h2g := Real.log_two_gt_d9
      norm_num
      nlinarith
    · have hk2' : 2 ≤ k := by omega
      have ihk := ih hk2'
      have hrec0 := sgHIccSum_two_pow_eq_odd_add_half_pred (k := k + 1) (by omega)
      have hrec : sgHIccSum (2 ^ (k + 1)) =
          sgHOddSum (2 ^ (k + 1)) + (1 / 2 : ℝ) * sgHIccSum (2 ^ k) := by
        simpa using hrec0
      have h7pow : 7 ≤ 2 ^ (k + 1) := by
        have h8 : 8 ≤ 2 ^ (k + 1) := by
          have h3 : 3 ≤ k + 1 := by omega
          have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
          have h8e : 2 ^ 3 = 8 := by norm_num
          rw [h8e] at h
          exact h
        omega
      have hodd0 := sgHOddSum_ge_log_sq_div_six_add_linear (2 ^ (k + 1)) h7pow
      rw [log_two_pow_nat (k + 1)] at hodd0
      have halg := strip2_step_algebra (((k + 1 : ℕ) : ℝ) * Real.log 2)
      have hxprev : (((k + 1 : ℕ) : ℝ) * Real.log 2) - Real.log 2 = (k : ℝ) * Real.log 2 := by
        have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by norm_num
        rw [hcast]
        ring
      rw [hxprev] at halg
      rw [hrec]
      have hpow2 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      rw [hpow2]
      linarith

/-- The refined lower bound for the truncated Selberg denominator at dyadic
cutoffs: leading coefficient `1/3`. -/
theorem truncatedSelbergDenominator_ge_refined
    (x z k : ℕ) (hz : 2 ^ k ≤ z) (hk : 2 ≤ k) :
    (Real.log (2 ^ k : ℕ)) ^ 2 / 3 + strip2f1 * Real.log (2 ^ k : ℕ) + strip2f0 -
        4 * (1 / 2 : ℝ) ^ k ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k) := by
  rw [log_two_pow_nat k]
  have hS := sgHIccSum_two_pow_ge_refined k hk
  have hR1 : 1 ≤ 2 ^ k := by
    have hpos : 0 < 2 ^ k := by positivity
    omega
  have hden := sum_sgH_Icc_le_truncatedSelbergDenominator x z (2 ^ k) hz hR1
  exact hS.trans hden


end PsiQ2

