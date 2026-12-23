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

end TypeI

end

end PsiQ2
