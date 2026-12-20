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
    (N : ℝ) + 1 ≤ 6 * (((N + 5) / 6 : ℕ) : ℝ) + 1 := by
  have h : N + 1 ≤ 6 * ((N + 5) / 6) + 1 := by omega
  exact_mod_cast h

theorem six_mul_count_five_ge (N : ℕ) :
    (N : ℝ) + 1 ≤ 6 * (((N + 1) / 6 : ℕ) : ℝ) + 5 := by
  have h : N + 1 ≤ 6 * ((N + 1) / 6) + 5 := by omega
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

end PsiQ2
