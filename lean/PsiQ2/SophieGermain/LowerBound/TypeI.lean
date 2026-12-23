import PsiQ2.SophieGermain.LowerBound.Vaughan
import Mathlib.NumberTheory.Chebyshev

/-!
# The type-I half: the short pieces of Vaughan's identity in progressions (Brief 64)

Vaughan's identity (`Vaughan.lean`, Brief 63) writes `Λ` as the bilinear piece
`Λ♭` plus short pieces. This module bounds the discrepancy of the short pieces
in arithmetic progressions, following Koukoulopoulos (GSM 203), Theorem 26.2
and Corollary 26.3 (book pages 280–281) and the trivial bound of page 279, as
extracted in `docs/sg_character_large_sieve.md` §20.1.

**Honesty frame, unchanged.** These are bounds for the discrepancy of short
convolutions in progressions. They hold for any coefficients of the stated
size, contain no prime-distribution content, and say nothing about primes in
progressions by themselves. The Brun survivor lower bound remains the
project's only unconditional lower-bound result.

## Arrangement

- The discrepancy `apDiscrepancy` is the book's `Δ_f(y; q, a)`: the class sum
  minus the **coprime** mean.
- The one counting input is an interleaving inequality: for a nonnegative
  nondecreasing weight, the sums over any two residue classes differ by at
  most the top weight. It gives the class counts (weight `1`) and replaces the
  partial summation of the source's (26.8) (weight `(log m)^v`).
- The convolution is expanded over its first variable; the discrepancy of
  `α ∗ g` is then `Σ_d α(d)·Δ_g(y/d; q, a·d̄)`, as in the proof of Theorem 26.2.
-/

namespace PsiQ2

open Finset
open scoped ArithmeticFunction

noncomputable section

namespace TypeI

open Vaughan

section Discrepancy

/-- **The discrepancy** `Δ_f(y; q, a)` of GSM 203 book page 278: the sum of
`f` over `n ≤ y` in the class `a (mod q)`, minus `1/φ(q)` times its sum over
the `n ≤ y` coprime to `q`. The source's `x` is real; the sums depend only on
its integer part. -/
def apDiscrepancy (f : ℕ → ℂ) (y q a : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.ModEq q n a), f n -
    (Nat.totient q : ℂ)⁻¹ * ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.Coprime n q), f n

/-- **Additivity** of the discrepancy in the sequence. -/
theorem apDiscrepancy_add (f g : ℕ → ℂ) (y q a : ℕ) :
    apDiscrepancy (fun n => f n + g n) y q a =
      apDiscrepancy f y q a + apDiscrepancy g y q a := by
  unfold apDiscrepancy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- **Subtractivity** of the discrepancy in the sequence. -/
theorem apDiscrepancy_sub (f g : ℕ → ℂ) (y q a : ℕ) :
    apDiscrepancy (fun n => f n - g n) y q a =
      apDiscrepancy f y q a - apDiscrepancy g y q a := by
  unfold apDiscrepancy
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- The discrepancy only sees the sequence at positive integers. -/
theorem apDiscrepancy_congr {f g : ℕ → ℂ} (h : ∀ n, 1 ≤ n → f n = g n) (y q a : ℕ) :
    apDiscrepancy f y q a = apDiscrepancy g y q a := by
  have hsum : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ n ∈ (Finset.Icc 1 y).filter P, f n = ∑ n ∈ (Finset.Icc 1 y).filter P, g n := by
    intro P _
    apply Finset.sum_congr rfl
    intro n hn
    exact h n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  unfold apDiscrepancy
  rw [hsum, hsum]

/-- The discrepancy depends on `a` only through its residue modulo `q`. -/
theorem apDiscrepancy_mod (f : ℕ → ℂ) (y q a : ℕ) :
    apDiscrepancy f y q (a % q) = apDiscrepancy f y q a := by
  unfold apDiscrepancy
  congr 2
  apply Finset.filter_congr
  intro n _
  unfold Nat.ModEq
  rw [Nat.mod_mod]

end Discrepancy

section Counting

/-! ## The interleaving inequality and the class counts -/

/-- The sum of a weight over the `m ∈ [1, Y]` in the class `b (mod q)`. -/
def classSum (w : ℕ → ℝ) (Y q b : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b), w m

/-- The residues modulo `q` that are coprime to `q`. -/
def coprimeReps (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => Nat.Coprime r q)

/-- There are `φ(q)` coprime residues. -/
theorem card_coprimeReps (q : ℕ) : (coprimeReps q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime, coprimeReps]
  congr 1
  apply Finset.filter_congr
  intro r _
  exact Nat.coprime_comm

/-- **The shift between two classes** — adding `(b − b') mod q` carries the
class `b'` into the class `b`. -/
theorem modEq_add_shift {q m b b' : ℕ} (hq : 1 ≤ q) (hm : Nat.ModEq q m b') :
    Nat.ModEq q (m + (b % q + (q - b' % q)) % q) b := by
  have hlt : b' % q < q := Nat.mod_lt _ hq
  have h1 : Nat.ModEq q ((b % q + (q - b' % q)) % q) (b % q + (q - b' % q)) :=
    Nat.mod_modEq _ _
  have h2 : Nat.ModEq q m (b' % q) := hm.trans (Nat.mod_modEq b' q).symm
  have h3 := h2.add h1
  have h4 : b' % q + (b % q + (q - b' % q)) = b % q + q := by omega
  rw [h4] at h3
  exact h3.trans ((Nat.add_modEq_right).trans (Nat.mod_modEq b q))

/-- **One direction of the interleaving inequality** — the class `b'` shifts
into the class `b` with nondecreasing weights, except for at most one element
near the top. -/
theorem classSum_le_classSum_add (w : ℕ → ℝ) (Y q b b' : ℕ) (hq : 1 ≤ q)
    (h0 : ∀ m, 0 ≤ w m) (hmono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ Y → w m ≤ w n) :
    classSum w Y q b' ≤ classSum w Y q b + w Y := by
  set δ := (b % q + (q - b' % q)) % q with hδ
  have hδq : δ < q := Nat.mod_lt _ hq
  unfold classSum
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')) (fun m => m + δ ≤ Y)]
  apply add_le_add
  · have hinj : Set.InjOn (fun m => m + δ)
        ↑(((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
          (fun m => m + δ ≤ Y)) :=
      fun m _ n _ h => Nat.add_right_cancel h
    calc ∑ m ∈ ((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
            (fun m => m + δ ≤ Y), w m
        ≤ ∑ m ∈ ((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
            (fun m => m + δ ≤ Y), w (m + δ) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          exact hmono m (m + δ) hm.1.1.1 (Nat.le_add_right _ _) hm.2
      _ = ∑ n ∈ (((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
            (fun m => m + δ ≤ Y)).image (fun m => m + δ), w n :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ (Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b), w n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨le_trans hm.1.1.1 (Nat.le_add_right _ _), hm.2⟩,
              modEq_add_shift hq hm.1.2⟩
          · intro n _ _
            exact h0 n
  · have hcard : (((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
        (fun m => ¬ m + δ ≤ Y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro m hm n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm hn
      apply (hm.1.2.trans hn.1.2.symm).eq_of_abs_lt
      rw [abs_lt]
      omega
    calc ∑ m ∈ ((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
            (fun m => ¬ m + δ ≤ Y), w m
        ≤ ∑ m ∈ ((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b')).filter
            (fun m => ¬ m + δ ≤ Y), w Y := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          exact hmono m Y hm.1.1.1 hm.1.1.2 le_rfl
      _ ≤ w Y := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_of_le_one_left (h0 Y) (by exact_mod_cast hcard)

/-- **The interleaving inequality** — for a nonnegative weight nondecreasing
on `[1, Y]`, the sums over any two residue classes modulo `q` differ by at
most `w Y`. -/
theorem abs_classSum_sub_le (w : ℕ → ℝ) (Y q b b' : ℕ) (hq : 1 ≤ q)
    (h0 : ∀ m, 0 ≤ w m) (hmono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ Y → w m ≤ w n) :
    |classSum w Y q b - classSum w Y q b'| ≤ w Y := by
  have h1 := classSum_le_classSum_add w Y q b b' hq h0 hmono
  have h2 := classSum_le_classSum_add w Y q b' b hq h0 hmono
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- The classes `0, …, q − 1` partition `[1, Y]`. -/
theorem sum_classSum_range (w : ℕ → ℝ) (Y q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range q, classSum w Y q r = ∑ m ∈ Finset.Icc 1 Y, w m := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 Y) (t := Finset.range q)
    (g := fun m => m % q) (fun m _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)) w]
  apply Finset.sum_congr rfl
  intro r hr
  unfold classSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro m _
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]

/-- The coprime classes partition the integers of `[1, Y]` coprime to `q`. -/
theorem sum_classSum_coprimeReps (w : ℕ → ℝ) (Y q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ coprimeReps q, classSum w Y q r =
      ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q), w m := by
  have hcop : ∀ m : ℕ, Nat.Coprime (m % q) q ↔ Nat.Coprime m q := by
    intro m
    unfold Nat.Coprime
    rw [Nat.gcd_comm m q, Nat.gcd_rec q m]
  have hmaps : ∀ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q),
      m % q ∈ coprimeReps q := by
    intro m hm
    rw [coprimeReps, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hq, (hcop m).mpr (Finset.mem_filter.mp hm).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps w]
  apply Finset.sum_congr rfl
  intro r hr
  rw [coprimeReps, Finset.mem_filter, Finset.mem_range] at hr
  unfold classSum
  rw [Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro m _
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hr.1]
  constructor
  · intro h
    exact ⟨(hcop m).mp (h ▸ hr.2), h⟩
  · exact fun h => h.2

/-- **The class count** — the number of `m ∈ [1, Y]` in a class modulo `q` is
within `1` of `Y/q`. -/
theorem abs_card_class_sub_le (Y q b : ℕ) (hq : 1 ≤ q) :
    |(((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m b)).card : ℝ) - (Y : ℝ) / q| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : ∀ r : ℕ, classSum (fun _ => 1) Y q r =
      (((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m r)).card : ℝ) := by
    intro r
    simp [classSum]
  have htot : ∑ r ∈ Finset.range q, classSum (fun _ => 1) Y q r = (Y : ℝ) := by
    rw [sum_classSum_range _ _ _ hq]
    simp
  have hdiff : |(q : ℝ) * classSum (fun _ => 1) Y q b - Y| ≤ q := by
    have hrw : (q : ℝ) * classSum (fun _ => 1) Y q b - Y =
        ∑ r ∈ Finset.range q,
          (classSum (fun _ => 1) Y q b - classSum (fun _ => 1) Y q r) := by
      rw [Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hrw]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_card_nsmul (Finset.range q)
      (fun r => |classSum (fun _ => 1) Y q b - classSum (fun _ => 1) Y q r|) 1
      (fun r _ => abs_classSum_sub_le (fun _ => 1) Y q b r hq (fun _ => zero_le_one)
        (fun _ _ _ _ _ => le_rfl))
    simpa using h
  rw [← hcard b]
  have hsplit : classSum (fun _ => 1) Y q b - (Y : ℝ) / q =
      ((q : ℝ) * classSum (fun _ => 1) Y q b - Y) / q := by
    field_simp
  rw [hsplit, abs_div, abs_of_pos hqR, div_le_one hqR]
  exact hdiff

/-- **The coprime count** — the number of `m ∈ [1, Y]` coprime to `q` is
within `φ(q)` of `φ(q)·Y/q`, by summing the class count over the `φ(q)`
coprime classes. -/
theorem abs_card_coprime_sub_le (Y q : ℕ) (hq : 1 ≤ q) :
    |(((Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q)).card : ℝ) -
        (Nat.totient q : ℝ) * Y / q| ≤ Nat.totient q := by
  have hcard : (((Finset.Icc 1 Y).filter (fun m => Nat.Coprime m q)).card : ℝ) =
      ∑ r ∈ coprimeReps q,
        (((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m r)).card : ℝ) := by
    have h := sum_classSum_coprimeReps (fun _ => 1) Y q hq
    simpa [classSum] using h.symm
  have hmain : (Nat.totient q : ℝ) * Y / q = ∑ _r ∈ coprimeReps q, (Y : ℝ) / q := by
    rw [Finset.sum_const, card_coprimeReps, nsmul_eq_mul, mul_div_assoc]
  rw [hcard, hmain, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_card_nsmul (coprimeReps q)
    (fun r => |(((Finset.Icc 1 Y).filter (fun m => Nat.ModEq q m r)).card : ℝ) - (Y : ℝ) / q|)
    1 (fun r _ => abs_card_class_sub_le Y q r hq)
  simpa [card_coprimeReps] using h

end Counting

section TypeIEstimate

/-! ## The type-I estimate (Theorem 26.2) -/

/-- **The discrepancy of a monotone weight** — if `g` agrees on positive
integers with a nonnegative weight `w` nondecreasing on `[1, Y]`, then
`|Δ_g(Y; q, a)| ≤ w Y`: the coprime mean is the average of the coprime class
sums, and the class of `a` differs from each by at most `w Y`. This is (26.8)
of the source, with constant `1`. -/
theorem norm_apDiscrepancy_le_of_monotone (g : ℕ → ℂ) (w : ℕ → ℝ) (Y q a : ℕ)
    (hq : 1 ≤ q) (hg : ∀ m, 1 ≤ m → g m = (w m : ℂ)) (h0 : ∀ m, 0 ≤ w m)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ Y → w m ≤ w n) :
    ‖apDiscrepancy g Y q a‖ ≤ w Y := by
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsum : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ m ∈ (Finset.Icc 1 Y).filter P, g m =
        ((∑ m ∈ (Finset.Icc 1 Y).filter P, w m : ℝ) : ℂ) := by
    intro P _
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m hm
    exact hg m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hreal : apDiscrepancy g Y q a =
      ((classSum w Y q a -
        (Nat.totient q : ℝ)⁻¹ * ∑ r ∈ coprimeReps q, classSum w Y q r : ℝ) : ℂ) := by
    unfold apDiscrepancy
    rw [hsum, hsum, sum_classSum_coprimeReps w Y q hq]
    unfold classSum
    push_cast
    ring
  have havg : classSum w Y q a -
        (Nat.totient q : ℝ)⁻¹ * ∑ r ∈ coprimeReps q, classSum w Y q r =
      (Nat.totient q : ℝ)⁻¹ *
        ∑ r ∈ coprimeReps q, (classSum w Y q a - classSum w Y q r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_coprimeReps, nsmul_eq_mul]
    field_simp
  have hsumabs : |∑ r ∈ coprimeReps q, (classSum w Y q a - classSum w Y q r)| ≤
      (Nat.totient q : ℝ) * w Y := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_card_nsmul (coprimeReps q)
      (fun r => |classSum w Y q a - classSum w Y q r|) (w Y)
      (fun r _ => abs_classSum_sub_le w Y q a r hq h0 hmono)
    simpa [card_coprimeReps] using h
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, havg, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hφ.le), inv_mul_le_iff₀ hφ]
  exact hsumabs

/-- **The expansion over a class** — the sum of `α ∗ g` over the `n ≤ y`
satisfying `P`, opened in the first variable. -/
theorem sum_filter_dirichletConvC (α g : ℕ → ℂ) (y : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.Icc 1 y).filter P, dirichletConvC α g n =
      ∑ d ∈ Finset.Icc 1 y, α d *
        ∑ m ∈ (Finset.Icc 1 (y / d)).filter (fun m => P (d * m)), g m := by
  unfold dirichletConvC
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨⟨hn1, hny⟩, hP⟩, hdvd, _⟩ := hp
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hn1
    have hdn : d ≤ n := Nat.le_of_dvd hn1 hdvd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    exact ⟨⟨hd1, hdn.trans hny⟩,
      ⟨Nat.div_pos hdn hd1, Nat.div_le_div_right hny⟩, by rw [hmul]; exact hP⟩
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hd1, _⟩, ⟨hm1, hmy⟩, hP⟩ := hp
    have hpos : 0 < d * m := Nat.mul_pos hd1 hm1
    have hle : d * m ≤ y := (Nat.mul_le_mul_left d hmy).trans (Nat.mul_div_le y d)
    exact ⟨⟨⟨hpos, hle⟩, hP⟩, Nat.dvd_mul_right d m, hpos.ne'⟩
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
    simp only [Nat.mul_div_cancel' hp.2.1]
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [Nat.mul_div_cancel_left m hp.1.1]
  · rintro ⟨n, d⟩ _
    rfl

/-- **The class of the cofactor** — the residue `a·d̄ (mod q)`. -/
def cofactorClass (q a d : ℕ) : ℕ := ((a : ZMod q) * (d : ZMod q)⁻¹).val

/-- For `d` coprime to `q`, `d·m ≡ a` exactly when `m ≡ a·d̄ (mod q)`. -/
theorem modEq_mul_iff_cofactorClass {q a d m : ℕ} (hq : 1 ≤ q) (hd : Nat.Coprime d q) :
    Nat.ModEq q (d * m) a ↔ Nat.ModEq q m (cofactorClass q a d) := by
  have : NeZero q := ⟨by omega⟩
  have hinv : (d : ZMod q) * (d : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one d hd
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, cofactorClass,
    ZMod.natCast_zmod_val, Nat.cast_mul]
  constructor
  · intro h
    calc (m : ZMod q) = (d : ZMod q) * (d : ZMod q)⁻¹ * m := by rw [hinv, one_mul]
      _ = (d : ZMod q) * m * (d : ZMod q)⁻¹ := by ring
      _ = (a : ZMod q) * (d : ZMod q)⁻¹ := by rw [h]
  · intro h
    calc (d : ZMod q) * m = (d : ZMod q) * ((a : ZMod q) * (d : ZMod q)⁻¹) := by rw [h]
      _ = (a : ZMod q) * ((d : ZMod q) * (d : ZMod q)⁻¹) := by ring
      _ = a := by rw [hinv, mul_one]

/-- A first variable sharing a factor with `q` cannot reach a reduced class. -/
theorem coprime_of_modEq_mul {q a d m : ℕ} (ha : Nat.Coprime a q)
    (h : Nat.ModEq q (d * m) a) : Nat.Coprime d q := by
  have hdm : Nat.Coprime (d * m) q := by
    unfold Nat.Coprime
    rw [h.gcd_eq]
    exact ha
  exact Nat.Coprime.coprime_mul_right hdm

/-- **The cancellation of the main terms** — the discrepancy of `α ∗ g` is
`Σ_{d ≤ y, (d,q)=1} α(d)·Δ_g(y/d; q, a·d̄)`, the identity opening the proof of
Theorem 26.2. -/
theorem apDiscrepancy_dirichletConvC (α g : ℕ → ℂ) (y q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    apDiscrepancy (dirichletConvC α g) y q a =
      ∑ d ∈ Finset.Icc 1 y, if Nat.Coprime d q then
        α d * apDiscrepancy g (y / d) q (cofactorClass q a d) else 0 := by
  unfold apDiscrepancy
  rw [sum_filter_dirichletConvC, sum_filter_dirichletConvC, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : Nat.Coprime d q
  · rw [ite_eq_left hd]
    have h1 : (Finset.Icc 1 (y / d)).filter (fun m => Nat.ModEq q (d * m) a) =
        (Finset.Icc 1 (y / d)).filter
          (fun m => Nat.ModEq q m (cofactorClass q a d)) :=
      Finset.filter_congr fun m _ => modEq_mul_iff_cofactorClass hq hd
    have h2 : (Finset.Icc 1 (y / d)).filter (fun m => Nat.Coprime (d * m) q) =
        (Finset.Icc 1 (y / d)).filter (fun m => Nat.Coprime m q) := by
      apply Finset.filter_congr
      intro m _
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_right hd
    rw [h1, h2]
    ring
  · rw [ite_eq_right hd]
    have h1 : (Finset.Icc 1 (y / d)).filter (fun m => Nat.ModEq q (d * m) a) = ∅ :=
      Finset.filter_false_of_mem fun m _ h => hd (coprime_of_modEq_mul ha h)
    have h2 : (Finset.Icc 1 (y / d)).filter (fun m => Nat.Coprime (d * m) q) = ∅ :=
      Finset.filter_false_of_mem fun m _ h => hd (Nat.Coprime.coprime_mul_right h)
    rw [h1, h2]
    simp

/-- **The type-I estimate, weighted form** — for any coefficients `α` and any
second factor agreeing with a nonnegative nondecreasing weight `w`,
`|Δ_{α∗g}(y; q, a)| ≤ w y · Σ_{d ≤ y} |α(d)|`. -/
theorem norm_apDiscrepancy_conv_le_of_monotone (α g : ℕ → ℂ) (w : ℕ → ℝ) (y q a : ℕ)
    (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hg : ∀ m, 1 ≤ m → g m = (w m : ℂ))
    (h0 : ∀ m, 0 ≤ w m) (hmono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ y → w m ≤ w n) :
    ‖apDiscrepancy (dirichletConvC α g) y q a‖ ≤ w y * ∑ d ∈ Finset.Icc 1 y, ‖α d‖ := by
  rw [apDiscrepancy_dirichletConvC α g y q a hq ha, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [Finset.mem_Icc] at hd
  split_ifs
  · have hle : y / d ≤ y := Nat.div_le_self y d
    have hpos : 1 ≤ y / d := Nat.div_pos hd.2 hd.1
    have hΔ := norm_apDiscrepancy_le_of_monotone g w (y / d) q (cofactorClass q a d) hq hg h0
      (fun m n hm hmn hn => hmono m n hm hmn (hn.trans hle))
    rw [norm_mul, mul_comm (w y)]
    exact mul_le_mul_of_nonneg_left (hΔ.trans (hmono _ _ hpos hle le_rfl)) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (h0 y) (norm_nonneg _)

/-- A sequence supported on `[1, D]` has norm sum over `[1, y]` at most its
norm sum over `[1, D]`. -/
theorem sum_norm_Icc_le_of_support (α : ℕ → ℂ) (D y : ℕ)
    (hα : ∀ d, d ∉ Finset.Icc 1 D → α d = 0) :
    ∑ d ∈ Finset.Icc 1 y, ‖α d‖ ≤ ∑ d ∈ Finset.Icc 1 D, ‖α d‖ := by
  rw [← Finset.sum_filter_of_ne (s := Finset.Icc 1 y) (p := fun d => d ∈ Finset.Icc 1 D)
    (f := fun d => ‖α d‖) (fun d _ hne => by
      by_contra h
      exact hne (by rw [hα d h, norm_zero]))]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd => (Finset.mem_filter.mp hd).2) (fun d _ _ => norm_nonneg _)

/-- **The sequence `log^v`** of Theorem 26.2, for a real exponent `v`. -/
def logPowSeq (v : ℝ) (n : ℕ) : ℂ := ((Real.log n ^ v : ℝ) : ℂ)

/-- **The `log^v` estimate with constant `1`** — sharper than the source's
`2`: for `α` supported on `[1, D]` and `v ≥ 0`,
`|Δ_{α∗log^v}(y; q, a)| ≤ (log y)^v · Σ_{d ≤ D} |α(d)|`. -/
theorem apDiscrepancy_conv_logPow_le (α : ℕ → ℂ) (D : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (hα : ∀ d, d ∉ Finset.Icc 1 D → α d = 0) (y q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    ‖apDiscrepancy (dirichletConvC α (logPowSeq v)) y q a‖ ≤
      Real.log y ^ v * ∑ d ∈ Finset.Icc 1 D, ‖α d‖ := by
  have h0 : ∀ m : ℕ, 0 ≤ Real.log m ^ v :=
    fun m => Real.rpow_nonneg (Real.log_natCast_nonneg m) v
  refine (norm_apDiscrepancy_conv_le_of_monotone α (logPowSeq v)
    (fun m => Real.log m ^ v) y q a hq ha (fun _ _ => rfl) h0 ?_).trans
    (mul_le_mul_of_nonneg_left (sum_norm_Icc_le_of_support α D y hα) (h0 y))
  intro m n hm hmn _
  exact Real.rpow_le_rpow (Real.log_natCast_nonneg m)
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) hv

/-- **The `α ∗ 1` estimate** — `|Δ_{α∗1}(y; q, a)| ≤ 2·Σ_{d ≤ D} |α(d)|`. -/
theorem apDiscrepancy_conv_one_le (α : ℕ → ℂ) (D : ℕ)
    (hα : ∀ d, d ∉ Finset.Icc 1 D → α d = 0) (y q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    ‖apDiscrepancy (dirichletConvC α oneSeq) y q a‖ ≤
      2 * ∑ d ∈ Finset.Icc 1 D, ‖α d‖ := by
  have h := norm_apDiscrepancy_conv_le_of_monotone α oneSeq (fun _ => 1) y q a hq ha
    (fun m hm => by
      unfold oneSeq
      rw [ite_eq_right (by omega : m ≠ 0), Complex.ofReal_one])
    (fun _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
  rw [one_mul] at h
  have hsupp := sum_norm_Icc_le_of_support α D y hα
  have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 D, ‖α d‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

/-- **The `α ∗ log` estimate** —
`|Δ_{α∗log}(y; q, a)| ≤ Σ_{d ≤ D} |α(d)| · log y`. -/
theorem apDiscrepancy_conv_log_le (α : ℕ → ℂ) (D : ℕ)
    (hα : ∀ d, d ∉ Finset.Icc 1 D → α d = 0) (y q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    ‖apDiscrepancy (dirichletConvC α logSeq) y q a‖ ≤
      (∑ d ∈ Finset.Icc 1 D, ‖α d‖) * Real.log y := by
  rw [mul_comm]
  refine (norm_apDiscrepancy_conv_le_of_monotone α logSeq (fun m => Real.log m) y q a hq ha
    (fun _ _ => rfl) Real.log_natCast_nonneg ?_).trans
    (mul_le_mul_of_nonneg_left (sum_norm_Icc_le_of_support α D y hα)
      (Real.log_natCast_nonneg y))
  intro m n hm hmn _
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

/-- **Theorem 26.2** — Koukoulopoulos (GSM 203, book page 280): for `v ≥ 0`,
`f` supported on `[1, D]`, `x ≥ 2`, `q ≥ 1` and `a` coprime to `q`,

`|Δ_{f∗log^v}(x; q, a)| ≤ 2·(log x)^v · Σ_{k ≤ D} |f(k)|`.

Elementary and unconditional, for arbitrary coefficients. -/
theorem theorem26_2_holds (x q a D : ℕ) (v : ℝ) (hv : 0 ≤ v) (f : ℕ → ℂ)
    (hf : ∀ k, k ∉ Finset.Icc 1 D → f k = 0) (_hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    ‖apDiscrepancy (dirichletConvC f (logPowSeq v)) x q a‖ ≤
      2 * Real.log x ^ v * ∑ k ∈ Finset.Icc 1 D, ‖f k‖ := by
  refine (apDiscrepancy_conv_logPow_le f D v hv hf x q a hq ha).trans ?_
  have hL : 0 ≤ Real.log x ^ v := Real.rpow_nonneg (Real.log_natCast_nonneg x) v
  have hS : 0 ≤ ∑ k ∈ Finset.Icc 1 D, ‖f k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have := mul_nonneg hL hS
  linarith

end TypeIEstimate

end TypeI

end

end PsiQ2
