/-
Copyright (c) 2026 Albert Jemmett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Albert Jemmett
-/
import PsiQ2.SophieGermain.LowerBound.CoprimeVarianceObligation

/-!
# The coprime variance large sieve, part 1 — discharging the obligation
(Brief 57)

This file proves `coprimeVarianceLargeSieve_holds : coprimeVarianceLargeSieve_obligation`
— the `q`-weighted coprime-class variance of an arbitrary complex coefficient
sequence over a window of length `N` is at most `Q·(Q+N)` times the squared
mass, with constant exactly `1` (in the sharper form `NQ + Q(Q+1)/2`).

**This is an unconditional *elementary* inequality about arbitrary coefficient
sequences.** No large sieve enters its proof: there are no characters, no
exponential sums, no coprimality detection kernels, no divisor expansions —
nothing beyond finite Cauchy–Schwarz, the coprime-class partition of the
window, and finite arithmetic. It is **not** a distribution estimate, not a
Bombieri–Vinogradov-type result, and says nothing about primes in arithmetic
progressions. The proof is exactly the arrangement of
`docs/sg_character_large_sieve.md` §13.9.2, written line by line there before
any formalization began.

## Structure

* `coprime_class_partition` — the exact reindexing: summing any weight over
  the coprime classes and then within classes equals summing it over the
  coprime integers of the window (the only structural input).
* `coprime_variance_expansion` — the exact variance expansion
  `Σ‖Z−M‖² = Σ‖Z‖² − φ(q)‖M‖²` per modulus.
* `card_window_modEq_le` — any residue class meets any window of length `N`
  in at most `N/q + 1` integers, as a finset-cardinality fact (in the exact
  nat form; the real-cast chain `Nat.cast_div_le` makes the final arithmetic
  exact).
* `norm_sq_sum_le_card_mul` — counting Cauchy–Schwarz for complex sums.
* `perModulus_coprime_variance_le` — the per-modulus assembly.
* `coprimeVarianceLargeSieve_holds` — the frozen obligation, discharged
  exactly as written.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

open Finset Real Complex DirichletCharacter ZMod ArithmeticFunction

namespace PsiQ2

section CountBound

/-- **At most one element of any fixed residue class in a window of length at
most `q`.** Two elements of the same class differ by a multiple of `q` smaller
than `q`, hence not at all. This is the entire spacing content of the count
bound. -/
theorem at_most_one_per_short_window (q M L a : ℕ) (hL : L ≤ q) :
    ((Finset.Ico M (M + L)).filter (· ≡ a [MOD q])).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
  have key : ∀ u v : ℕ, M ≤ u → u < M + L → M ≤ v → v < M + L →
      u ≡ a [MOD q] → v ≡ a [MOD q] → u ≤ v → u = v := by
    intro u v hul huh hvl hvh hua hva huv
    have hmod : u ≡ v [MOD q] := hua.trans hva.symm
    have hdvd : q ∣ v - u := (Nat.modEq_iff_dvd' huv).mp hmod
    have hlt : v - u < q := by omega
    have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  rcases le_total x y with hxy | hxy
  · exact key x y hx.1.1 hx.1.2 hy.1.1 hy.1.2 hx.2 hy.2 hxy
  · exact (key y x hy.1.1 hy.1.2 hx.1.1 hx.1.2 hy.2 hx.2 hxy).symm

/-- **The block count**: a window of length exactly `t·q` meets any residue
class in at most `t` integers — induction on the number of length-`q` blocks,
each contributing at most one. No division algebra anywhere in the count. -/
theorem card_modEq_blocks_le (q M a t : ℕ) :
    ((Finset.Ico M (M + t * q)).filter (· ≡ a [MOD q])).card ≤ t := by
  classical
  induction' t with t ih generalizing M
  · simp
  · have hunion : Finset.Ico M (M + t * q) ∪ Finset.Ico (M + t * q) (M + t * q + q) =
        Finset.Ico M (M + t * q + q) :=
      Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right M (t * q)) (Nat.le_add_right (M + t * q) q)
    have hend : M + (t + 1) * q = M + t * q + q := by ring
    have hdisj : Disjoint (Finset.Ico M (M + t * q)) (Finset.Ico (M + t * q) (M + t * q + q)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    have hdisjf : Disjoint
        ((Finset.Ico M (M + t * q)).filter (· ≡ a [MOD q]))
        ((Finset.Ico (M + t * q) (M + t * q + q)).filter (· ≡ a [MOD q])) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hone : ((Finset.Ico (M + t * q) (M + t * q + q)).filter (· ≡ a [MOD q])).card ≤ 1 :=
      at_most_one_per_short_window q (M + t * q) q a (le_refl q)
    calc ((Finset.Ico M (M + (t+1)*q)).filter (· ≡ a [MOD q])).card
        = ((Finset.Ico M (M + t*q) ∪ Finset.Ico (M + t*q) (M + t*q + q)).filter
            (· ≡ a [MOD q])).card := by
          rw [hend, ← hunion]
      _ = ((Finset.Ico M (M + t*q)).filter (· ≡ a [MOD q])).card +
            ((Finset.Ico (M + t*q) (M + t*q + q)).filter (· ≡ a [MOD q])).card := by
          rw [Finset.filter_union]
          exact Finset.card_union_of_disjoint hdisjf
      _ ≤ t + 1 := Nat.add_le_add (ih M) hone

/-- **The window count bound** (exact nat form): any residue class modulo `q`
meets the window `Ico M (M+N)` in at most `N/q + 1` integers. The window is
covered by `N/q + 1` consecutive length-`q` blocks, since
`N < (N/q + 1)·q`; the nat-division form is what makes the real-cast chain
through `Nat.cast_div_le` exact downstream. -/
theorem card_window_modEq_le (q M N a : ℕ) (hq : 1 ≤ q) :
    ((Finset.Ico M (M + N)).filter (· ≡ a [MOD q])).card ≤ N / q + 1 := by
  classical
  have hcover : Finset.Ico M (M + N) ⊆ Finset.Ico M (M + (N / q + 1) * q) := by
    apply Finset.Ico_subset_Ico_right
    have hdm := Nat.div_add_mod N q
    have hml : N % q < q := Nat.mod_lt N (by omega : 0 < q)
    have hlt : N < (N / q + 1) * q := by
      have hq1 : (N / q + 1) * q = q * (N / q) + q := by ring
      omega
    omega
  calc ((Finset.Ico M (M + N)).filter (· ≡ a [MOD q])).card
      ≤ ((Finset.Ico M (M + (N / q + 1) * q)).filter (· ≡ a [MOD q])).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hcover hx.1, hx.2⟩
    _ ≤ N / q + 1 := card_modEq_blocks_le q M a (N / q + 1)

end CountBound

section CountingCauchySchwarz

/-- **Counting Cauchy–Schwarz for complex sums**: the squared norm of a sum
over a finite set is at most the cardinality times the sum of squared norms —
the triangle inequality followed by real Cauchy–Schwarz at weight `1`, exactly
the pattern already machine-checked inside
`norm_sq_characterSum_changeLevel_le` (Brief 53), factored here as the
standalone form the per-class step consumes. -/
theorem norm_sq_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  have hsum : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
    have hnn : 0 ≤ ‖∑ i ∈ s, f i‖ := norm_nonneg _
    have hsnn : 0 ≤ ∑ i ∈ s, ‖f i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    nlinarith [hsum, hnn, hsnn]
  have hcs : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    rw [mul_comm (∑ i ∈ s, ‖f i‖ ^ 2) ((s.card : ℝ))] at h
    exact h
  exact le_trans hsq hcs

end CountingCauchySchwarz


section CoprimePartition

/-- **Coprimality transport across the modulus**: `(n % q)` is coprime to `q`
iff `n` is — the Euclidean-algorithm invariance of the gcd. -/
theorem coprime_mod_left_iff (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd q n = Nat.gcd (n % q) q := Nat.gcd_rec q n
  have h2 : Nat.gcd n q = Nat.gcd q n := Nat.gcd_comm n q
  omega

/-- **The inner collapse**: for a fixed integer `n`, the coprime classes of
`q` contribute the value `v` exactly once — through the class of `n % q` — if
`(n,q) = 1`, and not at all otherwise. This is the pointwise content of the
class partition: `n ≡ a (mod q)` with `(a,q) = 1` forces `(n,q) = 1`, and the
class representative in `range q` is unique. -/
theorem inner_collapse {β : Type*} [AddCommMonoid β] (q n : ℕ) (hq : 1 ≤ q) (v : β) :
    ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
      (if n ≡ a [MOD q] then v else 0) =
      if n.Coprime q then v else 0 := by
  classical
  by_cases hcop : n.Coprime q
  · rw [ite_eq_left hcop]
    have hmem : n % q ∈ (Finset.range q).filter (fun x => x.Coprime q) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt n (by omega : 0 < q), (coprime_mod_left_iff n q).mpr hcop⟩
    have hmodself : n ≡ n % q [MOD q] := by
      show n % q = (n % q) % q
      rw [Nat.mod_mod]
    rw [Finset.sum_eq_single (n % q)]
    · rw [ite_eq_left hmodself]
    · intro b hb hbne
      rw [Finset.mem_filter, Finset.mem_range] at hb
      rw [ite_eq_right]
      intro hcontra
      apply hbne
      have h1 : n % q = b % q := hcontra
      rw [Nat.mod_eq_of_lt hb.1] at h1
      exact h1.symm
    · intro habs
      exact absurd hmem habs
  · rw [ite_eq_right hcop]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    rw [ite_eq_right]
    intro hcontra
    apply hcop
    have h1 : n % q = b % q := hcontra
    rw [Nat.mod_eq_of_lt hb.1] at h1
    have hcop2 : (n % q).Coprime q := h1.symm ▸ hb.2
    exact (coprime_mod_left_iff n q).mp hcop2

/-- **The coprime-class partition** (exact identity, generic weight): summing
any weight over the coprime classes and then within each class equals summing
it over the coprime integers of the window. The only structural input of the
entire proof — no characters, no coprimality detection kernels. -/
theorem coprime_class_partition {β : Type*} [AddCommMonoid β] (q M N : ℕ) (hq : 1 ≤ q)
    (f : ℕ → β) :
    ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
      ∑ n ∈ Finset.Ico M (M + N), (if n ≡ a [MOD q] then f n else 0) =
      ∑ n ∈ Finset.Ico M (M + N), if n.Coprime q then f n else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact inner_collapse q n hq (f n)

/-- **Item 1 of the arrangement**: the coprime class sums add to the principal
character sum — the exact identity behind the cross term of the variance
expansion. At `q = 1` both sides are the total sum, uniformly. -/
theorem sum_coprime_classSumNat_eq (q M N : ℕ) (hq : 1 ≤ q) (cf : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), classSumNat q M N cf a =
      characterSum q M N cf (1 : DirichletCharacter ℂ q) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [characterSum_one_eq_coprime_nat q M N cf]
  unfold classSumNat
  exact coprime_class_partition q M N hq cf

end CoprimePartition

section VarianceExpansion

/-- **Pointwise variance expansion** for complex numbers:
`‖z − w‖² = ‖z‖² − 2·re(z·w̄) + ‖w‖²`, the real inner-product expansion in
its exact complex form. -/
theorem variance_pointwise (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * (starRingEnd ℂ) w).re + ‖w‖ ^ 2 := by
  have h := Complex.normSq_sub z w
  have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have h2 : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have h3 : Complex.normSq (z - w) = ‖z - w‖ ^ 2 := Complex.normSq_eq_norm_sq (z - w)
  linarith

/-- The coprime-class finset has cardinality `φ(q)` — mathlib's totient
count in the obligation's filter orientation (coprimality is symmetric). -/
theorem coprime_filter_card (q : ℕ) :
    ((Finset.range q).filter (fun x => x.Coprime q)).card = q.totient := by
  have hfin : (Finset.range q).filter (fun x => x.Coprime q) =
      (Finset.range q).filter (fun x => q.Coprime x) := by
    apply Finset.filter_congr
    intro x _
    exact Nat.coprime_comm
  rw [hfin]
  exact (Nat.totient_eq_card_coprime q).symm

/-- **The variance expansion algebra**, generic over the index finset: if the
values `Z a` sum to `c·Mv` where `c` is the finset cardinality, then the sum
of squared deviations from `Mv` is the sum of squares minus `c‖Mv‖²` — exact,
no inequality. -/
theorem variance_expansion_algebra {ι : Type*} (s : Finset ι) (Z : ι → ℂ) (Mv : ℂ)
    (c : ℝ) (hc : (s.card : ℝ) = c)
    (hsum : ∑ a ∈ s, Z a = (c : ℂ) * Mv) :
    ∑ a ∈ s, ‖Z a - Mv‖ ^ 2 = ∑ a ∈ s, ‖Z a‖ ^ 2 - c * ‖Mv‖ ^ 2 := by
  classical
  have hexp : ∑ a ∈ s, ‖Z a - Mv‖ ^ 2 =
      ∑ a ∈ s, (‖Z a‖ ^ 2 - 2 * (Z a * (starRingEnd ℂ) Mv).re + ‖Mv‖ ^ 2) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact variance_pointwise (Z a) Mv
  rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcross : ∑ a ∈ s, (Z a * (starRingEnd ℂ) Mv).re = c * ‖Mv‖ ^ 2 := by
    have h1 : ∑ a ∈ s, (Z a * (starRingEnd ℂ) Mv).re =
        (∑ a ∈ s, Z a * (starRingEnd ℂ) Mv).re := (Complex.re_sum s _).symm
    rw [h1, ← Finset.sum_mul, hsum]
    have h2 : ((c : ℂ) * Mv) * (starRingEnd ℂ) Mv = (c : ℂ) * (Mv * (starRingEnd ℂ) Mv) := by
      ring
    rw [h2, Complex.mul_conj]
    have h3 : ((c : ℂ) * ↑(Complex.normSq Mv)).re = c * ‖Mv‖ ^ 2 := by
      have hcn : Complex.normSq Mv = ‖Mv‖ ^ 2 := Complex.normSq_eq_norm_sq Mv
      rw [← hcn]
      have hr : ((c : ℂ) * ↑(Complex.normSq Mv)).re = c * (Complex.normSq Mv) := by
        have : ((c : ℂ) * ↑(Complex.normSq Mv)).re =
            c * ((Complex.normSq Mv : ℝ) : ℂ).re := by
          rw [Complex.mul_re]
          simp [Complex.ofReal_re, Complex.ofReal_im]
        rw [this, Complex.ofReal_re]
      exact hr
    exact h3
  have hconst : ∑ a ∈ s, ‖Mv‖ ^ 2 = c * ‖Mv‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hc]
  rw [← Finset.mul_sum, hcross, hconst]
  ring

/-- **Item 2 of the arrangement — the variance expansion** (exact identity):
the coprime-class variance of the windowed class sums about the coprime mean
expands as the sum of squares minus `φ(q)` times the squared mean. At `q = 1`
the single class coincides with the mean and both sides vanish — uniformly,
no edge patching. -/
theorem coprime_variance_expansion (q M N : ℕ) (hq : 1 ≤ q) (cf : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
        ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 =
      ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), ‖classSumNat q M N cf a‖ ^ 2 -
        (q.totient : ℝ) * ‖(q.totient : ℂ)⁻¹ *
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 := by
  classical
  have : NeZero q := ⟨by omega⟩
  set S1 := characterSum q M N cf (1 : DirichletCharacter ℂ q) with hS1def
  set Mv := (q.totient : ℂ)⁻¹ * S1 with hMvdef
  apply variance_expansion_algebra _ _ _ ((q.totient : ℝ)) _
  · have hsumZ : ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), classSumNat q M N cf a = S1 :=
      sum_coprime_classSumNat_eq q M N hq cf
    rw [hsumZ]
    have htne : (q.totient : ℂ) ≠ 0 := by
      have hp : 0 < q.totient := Nat.totient_pos.mpr (by omega : 0 < q)
      exact_mod_cast Nat.ne_of_gt hp
    rw [hMvdef]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ htne, one_mul]
  · rw [coprime_filter_card]

/-- The dropped form consumed downstream: discarding the nonpositive
completing term, the variance is at most the bare sum of squared class sums. -/
theorem coprime_variance_le_sum_sq (q M N : ℕ) (hq : 1 ≤ q) (cf : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
        ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
      ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), ‖classSumNat q M N cf a‖ ^ 2 := by
  rw [coprime_variance_expansion q M N hq cf]
  apply sub_le_self
  apply mul_nonneg (Nat.cast_nonneg _)
  apply pow_nonneg (norm_nonneg _)

end VarianceExpansion


section PerModulus

/-- The class sum is the sum over the class-filtered window — the
`sum_filter` reindexing consumed by the per-class Cauchy–Schwarz step. -/
theorem classSumNat_eq_sum_filter (q M N : ℕ) (cf : ℕ → ℂ) (a : ℕ) :
    classSumNat q M N cf a =
      ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), cf n := by
  classical
  unfold classSumNat
  rw [Finset.sum_filter]

/-- **The per-class Cauchy–Schwarz step**: the squared class sum is at most
`(N/q + 1)` times the squared mass within the class — the counting
Cauchy–Schwarz with the window count bound, in the exact real form. -/
theorem per_class_cs (q M N : ℕ) (hq : 1 ≤ q) (cf : ℕ → ℂ) (a : ℕ) :
    ‖classSumNat q M N cf a‖ ^ 2 ≤
      ((N : ℝ) / q + 1) * ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 := by
  classical
  rw [classSumNat_eq_sum_filter]
  have hcs := norm_sq_sum_le_card_mul ((Finset.Ico M (M + N)).filter (· ≡ a [MOD q])) cf
  have hcount : (((Finset.Ico M (M + N)).filter (· ≡ a [MOD q])).card : ℝ) ≤ (N : ℝ) / q + 1 := by
    have hnat := card_window_modEq_le q M N a hq
    have hcast : (((Finset.Ico M (M + N)).filter (· ≡ a [MOD q])).card : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
    push_cast at hcast
    linarith
  calc ‖∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), cf n‖ ^ 2
      ≤ (((Finset.Ico M (M + N)).filter (· ≡ a [MOD q])).card : ℝ) *
          ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 := hcs
    _ ≤ ((N : ℝ) / q + 1) * ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right hcount
        apply Finset.sum_nonneg
        intro n _
        exact pow_nonneg (norm_nonneg _) _

/-- The class masses partition the coprime mass — the `ℝ`-valued instance of
the partition identity, with the class-filtered sums reindexed by
`sum_filter`. -/
theorem coprime_mass_partition (q M N : ℕ) (hq : 1 ≤ q) (cf : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
      ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 =
      ∑ n ∈ Finset.Ico M (M + N), if n.Coprime q then ‖cf n‖ ^ 2 else 0 := by
  classical
  have key := coprime_class_partition q M N hq (fun n => (‖cf n‖ ^ 2 : ℝ))
  rw [← key]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_filter]

/-- **The per-modulus inequality** (WS2 item 2, the assembly of steps 2–4 of
the arrangement): for each modulus `q`, the `q`-weighted coprime-class
variance is at most `(N + q)` times the total squared mass of the window.
The chain: variance expansion with the completing term dropped, per-class
counting Cauchy–Schwarz at the uniform count `N/q + 1`, the class partition
of the mass, enlargement from coprime integers to the whole window by
nonnegativity of squares, and the exact real arithmetic `q·(N/q + 1) = N + q`. -/
theorem perModulus_coprime_variance_le (q M N : ℕ) (hq : 1 ≤ q) (cf : ℕ → ℂ) :
    (q : ℝ) * ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
        ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
      ((N : ℝ) + q) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
  classical
  have : NeZero q := ⟨by omega⟩
  -- the mass enlargement: coprime-restricted mass ≤ total mass
  have henlarge : ∑ n ∈ Finset.Ico M (M + N), (if n.Coprime q then ‖cf n‖ ^ 2 else 0) ≤
      ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro n _
    by_cases hc : n.Coprime q
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      exact pow_nonneg (norm_nonneg _) _
  -- step 3 assembled: the coprime-class sum of squared class sums ≤ (N/q+1)·mass
  have hstep3 : ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), ‖classSumNat q M N cf a‖ ^ 2 ≤
      ((N : ℝ) / q + 1) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
    have h1 : ∀ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
        ‖classSumNat q M N cf a‖ ^ 2 ≤
          ((N : ℝ) / q + 1) * ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 :=
      fun a _ => per_class_cs q M N hq cf a
    have h2 : ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), ‖classSumNat q M N cf a‖ ^ 2 ≤
        ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ((N : ℝ) / q + 1) * ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 :=
      Finset.sum_le_sum h1
    have h3 : ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ((N : ℝ) / q + 1) * ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 =
        ((N : ℝ) / q + 1) * ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have h4 := coprime_mass_partition q M N hq cf
    calc ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q), ‖classSumNat q M N cf a‖ ^ 2
        ≤ ((N : ℝ) / q + 1) * ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
            ∑ n ∈ (Finset.Ico M (M + N)).filter (· ≡ a [MOD q]), ‖cf n‖ ^ 2 := by
          rw [← h3]; exact h2
      _ = ((N : ℝ) / q + 1) * ∑ n ∈ Finset.Ico M (M + N), (if n.Coprime q then ‖cf n‖ ^ 2 else 0) := by
          rw [h4]
      _ ≤ ((N : ℝ) / q + 1) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left henlarge
          have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
          positivity
  -- the q-weighted assembly
  have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  calc (q : ℝ) * ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2
      ≤ (q : ℝ) * ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ‖classSumNat q M N cf a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (coprime_variance_le_sum_sq q M N hq cf) hqnn
    _ ≤ (q : ℝ) * (((N : ℝ) / q + 1) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep3 hqnn
    _ = ((N : ℝ) + q) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
        have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
        field_simp

end PerModulus


section Theorem

/-- **The finite arithmetic of the final summation**: the sum of `N + q` over
`q = 1, …, Q` is exactly `NQ + Q(Q+1)/2` — the sharper explicit constant the
proof delivers, in real form. -/
theorem sum_Icc_one_add_real (N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q) = N * Q + Q * (Q + 1) / 2 := by
  induction' Q with Q ih
  · simp
  · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1), ih]
    push_cast
    ring

/-- **The coprime variance large sieve, part 1** — the frozen obligation
`coprimeVarianceLargeSieve_obligation` discharged exactly as written.

This is an unconditional **elementary** inequality about arbitrary complex
coefficient sequences: the proof uses nothing beyond finite Cauchy–Schwarz,
the coprime-class partition of the window, and finite arithmetic. **No large
sieve enters it** — no characters, no exponential sums, no coprimality
detection, no divisor expansions. It is not a distribution estimate, not a
Bombieri–Vinogradov-type result, and says nothing about primes in arithmetic
progressions. The constant is exactly `1` at the bracket `Q·(Q+N)`, delivered
in the sharper form `NQ + Q(Q+1)/2` — the arrangement of
`docs/sg_character_large_sieve.md` §13.9.2 verbatim. The support hypothesis
is part of the frozen shape and is unused, as the audit predicted: the
inequality holds pointwise in the window regardless. -/
theorem coprimeVarianceLargeSieve_holds : coprimeVarianceLargeSieve_obligation := by
  classical
  intro N Q M hN hQ cf _hsupp
  -- the per-modulus bound at each q ∈ [1, Q]
  have hper : ∀ q ∈ Finset.Icc 1 Q,
      (q : ℝ) * ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
        ((N : ℝ) + q) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
    intro q hqmem
    rw [Finset.mem_Icc] at hqmem
    exact perModulus_coprime_variance_le q M N hqmem.1 cf
  -- sum over q and evaluate the finite arithmetic
  have hsumle : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
        ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 :=
    Finset.sum_le_sum hper
  have hfactor : ∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 =
      (∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q)) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
    rw [Finset.sum_mul]
  have hgauss := sum_Icc_one_add_real N Q
  have hmassnn : 0 ≤ ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro n _
    exact pow_nonneg (norm_nonneg _) _
  -- the constant comparison: NQ + Q(Q+1)/2 ≤ Q(Q+N) for Q ≥ 1
  have hconst : (N : ℝ) * Q + Q * (Q + 1) / 2 ≤ (Q : ℝ) * ((Q : ℝ) + N) := by
    have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
        ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
          ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2
      ≤ (∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q)) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
        calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) *
              ∑ a ∈ (Finset.range q).filter (fun x => x.Coprime q),
                ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
                  characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2
            ≤ ∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 :=
              hsumle
          _ = (∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + q)) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 :=
              hfactor
    _ = ((N : ℝ) * Q + Q * (Q + 1) / 2) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
        rw [hgauss]
    _ ≤ (Q : ℝ) * ((Q : ℝ) + N) * ∑ n ∈ Finset.Ico M (M + N), ‖cf n‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right hconst hmassnn

end Theorem

end PsiQ2
