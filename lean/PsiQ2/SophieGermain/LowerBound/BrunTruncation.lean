import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset

/-!
# Brun's truncation: the finite combinatorial core

This file implements the per-element truncation identities of Brun's pure sieve,
in subset language, as documented in `docs/sg_brun_sieve.md` §2.1 (Koukoulopoulos,
*The Distribution of Prime Numbers*, GSM 203, Chapter 17, equations (17.5)–(17.6);
Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, GSM 163,
§I.4.2, Theorem 4.1).

Everything here is finite algebra over finsets of natural numbers. There is no
analytic content and no Sophie Germain content in this file: the sieve instance
appears only in later files, where `S` is instantiated as the set of primes up
to the sieve level dividing the sifted value.

The pointwise substance of Brun's pure sieve: for a finite set `S` of prime
factors, the alternating sum of `(−1)^#s` over subsets `s ⊆ S` of cardinality at
most `t` evaluates exactly as `(−1)^t · C(#S − 1, t)` when `S` is nonempty, hence
is a lower bound for the survivor indicator `1_{S = ∅}` at odd `t` and an upper
bound at even `t`.
-/

namespace PsiQ2

open Finset

/-- The truncated alternating subset sum: the sum of `(−1)^#s` over the subsets
`s` of `S` of cardinality at most `t`. This is Brun's truncation weight in subset
language (`docs/sg_brun_sieve.md` §2.1). -/
def truncAltSum (S : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ s ∈ S.powerset.filter (fun s => s.card ≤ t), (-1 : ℤ) ^ s.card

/-- The survivor indicator of a set of prime factors: `1` if there are none,
`0` otherwise. -/
def survivorInd (S : Finset ℕ) : ℤ :=
  if S = ∅ then 1 else 0

/-- The truncated sum at level `0` is always `1`: only the empty subset
contributes. -/
theorem truncAltSum_zero (S : Finset ℕ) : truncAltSum S 0 = 1 := by
  unfold truncAltSum
  have hfilter : S.powerset.filter (fun s => s.card ≤ 0) = {∅} := by
    ext s
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · intro h
      have hcard : s.card = 0 := by omega
      exact Finset.card_eq_zero.mp hcard
    · intro h
      subst h
      exact ⟨empty_subset _, by simp⟩
  rw [hfilter]
  simp

/-- For empty `S` the truncated sum is `1` at every level: only the empty subset
ever contributes. -/
theorem truncAltSum_empty (t : ℕ) : truncAltSum ∅ t = 1 := by
  unfold truncAltSum
  have hfilter : (∅ : Finset ℕ).powerset.filter (fun s => s.card ≤ t) = {∅} := by
    ext s
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · intro h
      exact Finset.subset_empty.mp h.1
    · intro h
      subst h
      exact ⟨empty_subset _, by simp⟩
  rw [hfilter]
  simp

/-- The layer-cake decomposition of the truncated powerset: the subsets of
cardinality at most `t + 1` split disjointly into those of cardinality at most
`t` and those of cardinality exactly `t + 1`. -/
theorem powerset_filter_card_le_succ (S : Finset ℕ) (t : ℕ) :
    S.powerset.filter (fun s => s.card ≤ t + 1) =
      S.powerset.filter (fun s => s.card ≤ t) ∪ S.powersetCard (t + 1) := by
  ext s
  simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
  constructor
  · intro h
    by_cases ht : s.card ≤ t
    · exact Or.inl ⟨h.1, ht⟩
    · exact Or.inr ⟨h.1, by omega⟩
  · intro h
    rcases h with ⟨hs, ht⟩ | ⟨hs, hcard⟩
    · exact ⟨hs, by omega⟩
    · exact ⟨hs, by omega⟩

/-- The two pieces of the layer-cake decomposition are disjoint, since cardinalities
differ. -/
theorem disjoint_powerset_filter_powersetCard (S : Finset ℕ) (t : ℕ) :
    Disjoint (S.powerset.filter (fun s => s.card ≤ t)) (S.powersetCard (t + 1)) := by
  rw [Finset.disjoint_left]
  intro s hs hsC
  rw [mem_filter] at hs
  rw [mem_powersetCard] at hsC
  obtain ⟨-, hsle⟩ := hs
  obtain ⟨-, hseq⟩ := hsC
  omega

/-- The exact-cardinality layer sums to `C(#S, t + 1)` copies of the sign. -/
theorem sum_powersetCard_sign (S : Finset ℕ) (t : ℕ) :
    ∑ s ∈ S.powersetCard (t + 1), (-1 : ℤ) ^ s.card =
      (-1 : ℤ) ^ (t + 1) * (S.card.choose (t + 1) : ℤ) := by
  have h : ∑ s ∈ S.powersetCard (t + 1), (-1 : ℤ) ^ s.card =
      ∑ s ∈ S.powersetCard (t + 1), (-1 : ℤ) ^ (t + 1) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mem_powersetCard] at hs
    rw [hs.2]
  rw [h, Finset.sum_const, card_powersetCard, nsmul_eq_mul]
  ring

/-- The recurrence for the truncated alternating sum: the increment from level
`t` to level `t + 1` is the sign times `C(#S, t + 1)`. -/
theorem truncAltSum_succ (S : Finset ℕ) (t : ℕ) :
    truncAltSum S (t + 1) =
      truncAltSum S t + (-1 : ℤ) ^ (t + 1) * (S.card.choose (t + 1) : ℤ) := by
  unfold truncAltSum
  rw [powerset_filter_card_le_succ, Finset.sum_union (disjoint_powerset_filter_powersetCard S t),
    sum_powersetCard_sign]

/-- The closed form satisfies the same recurrence, by Pascal's rule with signs:
this is the algebraic heart of the truncation identity (`docs/sg_brun_sieve.md`
§2.4 — the identity the monographs obtain "by induction on t"). Pascal's rule
`C(k+1, t+1) = C(k, t) + C(k, t+1)` is exactly the statement that both sides of
the truncation recurrence agree. -/
theorem sign_choose_succ_rec (k : ℕ) (t : ℕ) :
    (-1 : ℤ) ^ (t + 1) * (k.choose (t + 1) : ℤ) =
      (-1 : ℤ) ^ t * (k.choose t : ℤ) +
        (-1 : ℤ) ^ (t + 1) * ((k + 1).choose (t + 1) : ℤ) := by
  have hpascal : (k + 1).choose (t + 1) = k.choose t + k.choose (t + 1) :=
    Nat.choose_succ_succ k t
  rw [hpascal]
  push_cast
  have hsign : (-1 : ℤ) ^ (t + 1) = -((-1 : ℤ) ^ t) := by
    rw [pow_succ]
    ring
  rw [hsign]
  ring

/-- **The truncation evaluation theorem.** For `S` with `k + 1` elements (i.e. any
nonempty `S`), the truncated alternating sum at level `t` is exactly
`(−1)^t · C(k, t)`. In terms of `j = #S` prime factors this is `(−1)^t C(j−1, t)`:
the `1 ≤ j ≤ t` cases are the vanishing of the binomial coefficient, the `j > t`
case is the nonzero signed value (`docs/sg_brun_sieve.md` §2.1). -/
theorem truncAltSum_eq_sign_choose (S : Finset ℕ) (t : ℕ) :
    truncAltSum S t =
      if S = ∅ then 1 else (-1 : ℤ) ^ t * ((S.card - 1).choose t : ℤ) := by
  by_cases hS : S = ∅
  · subst hS
    rw [truncAltSum_empty]
    simp
  · simp only [hS, ite_false]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hk1 : 1 ≤ S.card := Finset.Nonempty.card_pos hne
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    have hsub : S.card - 1 = k := by omega
    rw [hsub]
    induction t with
    | zero =>
        rw [truncAltSum_zero]
        simp
    | succ t ih =>
        rw [truncAltSum_succ, ih, hk]
        exact (sign_choose_succ_rec k t).symm

/-- **The pointwise comparison theorem, lower-bound side.** At odd truncation
level the truncated alternating sum never exceeds the survivor indicator: it is
`1` when there are no prime factors, `0` when there are few, and negative when
there are many (`docs/sg_brun_sieve.md` §2.1 — Tenenbaum Thm. 4.1, Koukoulopoulos
(17.6)). This is the combinatorial engine of Brun's lower-bound sieve. -/
theorem truncAltSum_le_survivorInd_of_odd (S : Finset ℕ) {t : ℕ} (ht : Odd t) :
    truncAltSum S t ≤ survivorInd S := by
  rw [truncAltSum_eq_sign_choose]
  unfold survivorInd
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ite_false]
    rw [ht.neg_one_pow]
    have hchoose : (0 : ℤ) ≤ ((S.card - 1).choose t : ℤ) := by
      exact_mod_cast Nat.zero_le _
    linarith

/-- **The pointwise comparison theorem, upper-bound side.** At even truncation
level the truncated alternating sum never lies below the survivor indicator
(`docs/sg_brun_sieve.md` §2.1). Only the odd direction is load-bearing for this
project; the even direction is the same proof and completes the picture. -/
theorem survivorInd_le_truncAltSum_of_even (S : Finset ℕ) {t : ℕ} (ht : Even t) :
    survivorInd S ≤ truncAltSum S t := by
  rw [truncAltSum_eq_sign_choose]
  unfold survivorInd
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ite_false]
    rw [Even.neg_one_pow ht, one_mul]
    exact_mod_cast Nat.zero_le _

end PsiQ2
