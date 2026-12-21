import PsiQ2.SophieGermain.LowerBound.Basic

/-!
# Chen's weighting device: the finite combinatorial core

This module implements route document §4.1 node A1: the weighting device of
Chen's theorem as pure finite combinatorics, with no analytic input.  The
weight of an integer `m` is defined exactly as in the literature (Halberstam's
Astérisque account; Matomäki–Shao Appendix A):

```
w(m) = 1 - (1/2)·#{p₁ ∈ [z,y) : p₁ | m}
           - (1/2)·#{factorisations m = p₁p₂p₃ with z ≤ p₁ < y ≤ p₂, p₁p₂² ≤ N}
           - #{factorisations m = p₁p₂p₃ with y ≤ p₁ ≤ p₂, p₁p₂² ≤ N}
```

(here written in the integerised form `2·w(m)` so that all arithmetic is in ℤ).
The central theorem `chenWeight2_pos_length_le_two` is the combinatorial heart
of Chen's theorem: *if the weight is positive and `m` has no prime factor below
`z` and no squared prime factor in `[z,y)`, then `m` has at most two prime
factors counted with multiplicity* — i.e. `m` is a `P₂` in the sense of the
project's `IsAlmostPrime 2` (route document §3.8).  The numerology hypothesis
`N < z·y³` is exactly the exponents `x^{1/10}`, `x^{1/3−ε}` of the literature,
abstracted.

Everything in this file is proved; the analytic inputs never enter — they are
confined to the `Conditional*` files (route document §4.1 layer C).
-/

namespace PsiQ2

open Finset

/-- The triples counted with weight `1/2` in Chen's device: prime triples
`(p₁, p₂, p₃)` with product `m`, the smallest constrained to `[z, y)`, the
middle one at least `y` and not too large (route document §4.1, node A1).
Enumerated inside the finite cube `[0, m]³` — the definition is never
evaluated; only membership matters. -/
def chenTriplesSmall (z y N m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m)).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 * t.2.1 * t.2.2 = m ∧
    z ≤ t.1 ∧ t.1 < y ∧ y ≤ t.2.1 ∧ t.1 * t.2.1 ^ 2 ≤ N ∧ z ≤ t.2.2

/-- The triples counted with weight `1` in Chen's device: as
`chenTriplesSmall` but with both small factors at least `y` (route document
§4.1, node A1). -/
def chenTriplesLarge (z y N m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m)).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 * t.2.1 * t.2.2 = m ∧
    y ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.1 * t.2.1 ^ 2 ≤ N ∧ z ≤ t.2.2

theorem mem_chenTriplesSmall {z y N m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ chenTriplesSmall z y N m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      z ≤ p₁ ∧ p₁ < y ∧ y ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ N ∧ z ≤ p₃ ∧
      p₁ ≤ m ∧ p₂ ≤ m ∧ p₃ ≤ m := by
  unfold chenTriplesSmall
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le, true_and]
  tauto

/-- Membership in the large-triples set, unfolded (route document §4.1,
node A1). -/
theorem mem_chenTriplesLarge {z y N m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ chenTriplesLarge z y N m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      y ≤ p₁ ∧ p₁ ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ N ∧ z ≤ p₃ ∧
      p₁ ≤ m ∧ p₂ ≤ m ∧ p₃ ≤ m := by
  unfold chenTriplesLarge
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le, true_and]
  tauto

/-- The number of distinct prime factors of `m` in the interval `[z, y)` — the
count entering the first correction term of Chen's weight (route document §4.1,
node A1). -/
def chenSmallCount (z y m : ℕ) : ℕ :=
  (m.primeFactors.filter fun p => z ≤ p ∧ p < y).card

/-- Chen's weight, integerised: `chenWeight2 z y N m = 2·w(m)` where `w` is the
literature weight (route document §4.1, node A1).  Integer arithmetic avoids
the halves. -/
def chenWeight2 (z y N m : ℕ) : ℤ :=
  2 - (chenSmallCount z y m : ℤ) - ((chenTriplesSmall z y N m).card : ℤ) -
    2 * ((chenTriplesLarge z y N m).card : ℤ)

/-- First witness construction (route document §4.1, node A1, case `a = 1`):
if `m` has exactly one distinct prime factor in `[z, y)`, at least three prime
factors counted with multiplicity, and the numerology `N < z·y³` holds, then a
small-type triple exists. -/
theorem chenTriplesSmall_nonempty_of_small_one {z y N m : ℕ}
    (hzy : z ≤ y) (hN : N < z * y ^ 3) (hmN : m ≤ N) (hm0 : m ≠ 0)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (hsqfree : ∀ p : ℕ, p.Prime → z ≤ p → p < y → ¬ p ^ 2 ∣ m)
    (ha : chenSmallCount z y m = 1)
    (hlen : 3 ≤ m.primeFactorsList.length) :
    (chenTriplesSmall z y N m).Nonempty := by
  -- extract the unique small prime factor p₁
  have hcard : ((m.primeFactors.filter fun p => z ≤ p ∧ p < y).card = 1) := ha
  rw [Finset.card_eq_one] at hcard
  obtain ⟨p₁, hp₁eq⟩ := hcard
  have hp₁mem : p₁ ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y) := by
    rw [hp₁eq]; exact Finset.mem_singleton_self p₁
  rw [Finset.mem_filter] at hp₁mem
  obtain ⟨hp₁fac, hp₁z, hp₁y⟩ := hp₁mem
  rw [Nat.mem_primeFactors] at hp₁fac
  obtain ⟨hp₁prime, hp₁dvd, -⟩ := hp₁fac
  -- every other prime factor q of m satisfies y ≤ q
  have hqy : ∀ q : ℕ, q.Prime → q ∣ m → q ≠ p₁ → y ≤ q := by
    intro q hqprime hqdvd hqne
    have hqz : z ≤ q := hfac q hqprime hqdvd
    by_contra hlt
    have hqmem : q ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y) := by
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, hm0⟩, hqz, Nat.lt_of_not_ge hlt⟩
    rw [hp₁eq] at hqmem
    exact hqne (Finset.mem_singleton.mp hqmem)
  -- p₁ occurs exactly once, so m = p₁·M with p₁ ∤ M
  have hsq := hsqfree p₁ hp₁prime hp₁z hp₁y
  set M := m / p₁ with hMdef
  have hm_eq : m = p₁ * M := (Nat.mul_div_cancel' hp₁dvd).symm
  have hM0 : M ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm_eq
    exact hm0 hm_eq
  have hp₁ndvdM : ¬ p₁ ∣ M := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    have hsq2 : p₁ ^ 2 ∣ m := by
      use k
      rw [hm_eq, hk]; ring
    exact hsq hsq2
  -- the lengths: Ω(m) = 1 + Ω(M)
  have hperm := Nat.perm_primeFactorsList_mul hp₁prime.pos.ne' hM0
  have hp₁list : p₁.primeFactorsList = [p₁] := Nat.primeFactorsList_prime hp₁prime
  have hlenM : M.primeFactorsList.length + 1 = m.primeFactorsList.length := by
    have h := hperm.length_eq
    rw [← hm_eq, hp₁list] at h
    simp at h
    omega
  have hlenMge : 2 ≤ M.primeFactorsList.length := by omega
  -- every prime factor of M is at least y
  have hallM : ∀ q ∈ M.primeFactorsList, y ≤ q := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqdvdM : q ∣ M := Nat.dvd_of_mem_primeFactorsList hq
    have hqdvdm : q ∣ m := by
      rw [hm_eq]
      exact dvd_mul_of_dvd_right hqdvdM p₁
    have hqne : q ≠ p₁ := by
      intro heq
      rw [heq] at hqdvdM
      exact hp₁ndvdM hqdvdM
    exact hqy q hqprime hqdvdm hqne
  -- numerology forces Ω(M) = 2
  have hlenM2 : M.primeFactorsList.length = 2 := by
    by_contra hne
    have hge3 : 3 ≤ M.primeFactorsList.length := by omega
    have hprodlow := pow_le_list_prod_of_forall_le y M.primeFactorsList hallM
    rw [Nat.prod_primeFactorsList hM0] at hprodlow
    have hylt : 0 < y := by omega
    have hy3 : y ^ 3 ≤ M :=
      (Nat.pow_le_pow_right hylt hge3).trans hprodlow
    have hz1 : z ≤ p₁ := hp₁z
    have hmul : z * y ^ 3 ≤ p₁ * M := Nat.mul_le_mul hz1 hy3
    rw [← hm_eq] at hmul
    omega
  -- extract M = q₁q₂ with q₁ ≤ q₂ primes, both ≥ y
  rw [List.length_eq_two] at hlenM2
  obtain ⟨q₁, q₂, hqlist⟩ := hlenM2
  have hq₁mem : q₁ ∈ M.primeFactorsList := by rw [hqlist]; simp
  have hq₂mem : q₂ ∈ M.primeFactorsList := by rw [hqlist]; simp
  have hq₁prime : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq₁mem
  have hq₂prime : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq₂mem
  have hq₁y : y ≤ q₁ := hallM q₁ hq₁mem
  have hq₂y : y ≤ q₂ := hallM q₂ hq₂mem
  have hsorted := Nat.primeFactorsList_sorted M
  rw [hqlist] at hsorted
  have hq12 : q₁ ≤ q₂ := by
    simpa using hsorted (show (0 : Fin 2) ≤ (1 : Fin 2) by simp)
  have hMprod : q₁ * q₂ = M := by
    have h := Nat.prod_primeFactorsList hM0
    rw [hqlist] at h
    simpa using h
  -- assemble the witness triple (p₁, q₁, q₂)
  refine ⟨(p₁, q₁, q₂), ?_⟩
  rw [mem_chenTriplesSmall]
  have hprod3 : p₁ * q₁ * q₂ = m := by
    rw [mul_assoc, hMprod, hm_eq]
  have hp₁le : p₁ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hp₁dvd
  have hq₁le : q₁ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
    ((Nat.dvd_of_mem_primeFactorsList hq₁mem).trans ⟨p₁, by rw [hm_eq]; ring⟩)
  have hq₂le : q₂ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
    ((Nat.dvd_of_mem_primeFactorsList hq₂mem).trans ⟨p₁, by rw [hm_eq]; ring⟩)
  refine ⟨hp₁prime, hq₁prime, hq₂prime, hprod3, hp₁z, hp₁y, hq₁y, ?_, ?_, hp₁le, hq₁le, hq₂le⟩
  · -- p₁q₁² ≤ p₁q₁q₂ = m ≤ N
    have hq1sq : q₁ ^ 2 ≤ q₁ * q₂ := by
      rw [pow_two]
      exact Nat.mul_le_mul_left q₁ hq12
    have h1 : p₁ * q₁ ^ 2 ≤ m := by
      calc p₁ * q₁ ^ 2 ≤ p₁ * (q₁ * q₂) := Nat.mul_le_mul_left p₁ hq1sq
        _ = p₁ * M := by rw [hMprod]
        _ = m := hm_eq.symm
    exact h1.trans hmN
  · exact hzy.trans hq₂y

/-- Second witness construction (route document §4.1, node A1, case `a = 0`):
if `m` has no prime factor in `[z, y)` at all and at least three prime factors
counted with multiplicity, then a large-type triple exists. -/
theorem chenTriplesLarge_nonempty_of_small_zero {z y N m : ℕ}
    (hzy : z ≤ y) (hN : N < z * y ^ 3) (hmN : m ≤ N) (hm0 : m ≠ 0)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (ha : chenSmallCount z y m = 0)
    (hlen : 3 ≤ m.primeFactorsList.length) :
    (chenTriplesLarge z y N m).Nonempty := by
  -- no prime factor in [z,y): every prime factor q of m has y ≤ q
  have hqy : ∀ q : ℕ, q.Prime → q ∣ m → y ≤ q := by
    intro q hqprime hqdvd
    have hqz : z ≤ q := hfac q hqprime hqdvd
    by_contra hlt
    have hqmem : q ∈ m.primeFactors.filter (fun p => z ≤ p ∧ p < y) := by
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, hm0⟩, hqz, Nat.lt_of_not_ge hlt⟩
    have hempty : m.primeFactors.filter (fun p => z ≤ p ∧ p < y) = ∅ :=
      Finset.card_eq_zero.mp ha
    rw [hempty] at hqmem
    exact Finset.notMem_empty q hqmem
  -- every element of the factor list is ≥ y
  have hallM : ∀ q ∈ m.primeFactorsList, y ≤ q := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    exact hqy q hqprime (Nat.dvd_of_mem_primeFactorsList hq)
  -- numerology forces length exactly 3
  have hlen3 : m.primeFactorsList.length = 3 := by
    by_contra hne
    have hge4 : 4 ≤ m.primeFactorsList.length := by omega
    have hprodlow := pow_le_list_prod_of_forall_le y m.primeFactorsList hallM
    rw [Nat.prod_primeFactorsList hm0] at hprodlow
    have hylt : 0 < y := by
      rcases Nat.eq_zero_or_pos y with hy0 | hypos
      · rw [hy0] at hzy hN
        simp at hN
      · exact hypos
    have hy4 : y ^ 4 ≤ m :=
      (Nat.pow_le_pow_right hylt hge4).trans hprodlow
    -- zy³ ≤ y⁴ since z ≤ y
    have hzy4 : z * y ^ 3 ≤ y ^ 4 := by
      calc z * y ^ 3 ≤ y * y ^ 3 := Nat.mul_le_mul_right (y ^ 3) hzy
        _ = y ^ 4 := by ring
    omega
  -- extract the three sorted factors
  rw [List.length_eq_three] at hlen3
  obtain ⟨q₁, q₂, q₃, hqlist⟩ := hlen3
  have hq₁mem : q₁ ∈ m.primeFactorsList := by rw [hqlist]; simp
  have hq₂mem : q₂ ∈ m.primeFactorsList := by rw [hqlist]; simp
  have hq₃mem : q₃ ∈ m.primeFactorsList := by rw [hqlist]; simp
  have hq₁prime : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq₁mem
  have hq₂prime : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq₂mem
  have hq₃prime : q₃.Prime := Nat.prime_of_mem_primeFactorsList hq₃mem
  have hq₁y : y ≤ q₁ := hallM q₁ hq₁mem
  have hq₂y : y ≤ q₂ := hallM q₂ hq₂mem
  have hq₃y : y ≤ q₃ := hallM q₃ hq₃mem
  have hsorted := Nat.primeFactorsList_sorted m
  rw [hqlist] at hsorted
  have hq12 : q₁ ≤ q₂ := by
    simpa using hsorted (show (0 : Fin 3) ≤ (1 : Fin 3) by simp)
  have hq23 : q₂ ≤ q₃ := by
    simpa using hsorted (show (1 : Fin 3) ≤ (2 : Fin 3) by simp)
  have hmprod : q₁ * q₂ * q₃ = m := by
    have h := Nat.prod_primeFactorsList hm0
    rw [hqlist] at h
    simp at h
    rw [mul_assoc]
    exact h
  -- assemble the witness triple (q₁, q₂, q₃)
  refine ⟨(q₁, q₂, q₃), ?_⟩
  rw [mem_chenTriplesLarge]
  have hq₁le : q₁ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactorsList hq₁mem)
  have hq₂le : q₂ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactorsList hq₂mem)
  have hq₃le : q₃ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactorsList hq₃mem)
  refine ⟨hq₁prime, hq₂prime, hq₃prime, hmprod, hq₁y, hq12, ?_, ?_, hq₁le, hq₂le, hq₃le⟩
  · -- q₁q₂² ≤ q₁q₂q₃ = m ≤ N
    have hq2sq : q₂ ^ 2 ≤ q₂ * q₃ := by
      rw [pow_two]
      exact Nat.mul_le_mul_left q₂ hq23
    have h1 : q₁ * q₂ ^ 2 ≤ m := by
      calc q₁ * q₂ ^ 2 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ hq2sq
        _ = q₁ * q₂ * q₃ := by ring
        _ = m := hmprod
    exact h1.trans hmN
  · exact hzy.trans hq₃y

/-- The combinatorial heart of Chen's theorem (route document §4.1, node A1):
positive weight forces the almost-prime conclusion.  If `m ≤ N` has no prime
factor below `z`, no squared prime factor in `[z, y)`, and the numerology
`N < z·y³` holds, then positivity of the integerised Chen weight implies
`Ω(m) ≤ 2` — the integer is a `P₂`. -/
theorem chenWeight2_pos_length_le_two {z y N m : ℕ}
    (hzy : z ≤ y) (hN : N < z * y ^ 3)
    (hmN : m ≤ N) (hm0 : m ≠ 0)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (hsqfree : ∀ p : ℕ, p.Prime → z ≤ p → p < y → ¬ p ^ 2 ∣ m)
    (hw : 0 < chenWeight2 z y N m) :
    m.primeFactorsList.length ≤ 2 := by
  unfold chenWeight2 at hw
  by_contra hlen3
  have hlen : 3 ≤ m.primeFactorsList.length := by omega
  -- the weight inequality forces the small count to be 0 or 1
  set a := chenSmallCount z y m with ha_def
  have ht1nn : (0 : ℤ) ≤ ((chenTriplesSmall z y N m).card : ℤ) := by omega
  have ht2nn : (0 : ℤ) ≤ ((chenTriplesLarge z y N m).card : ℤ) := by omega
  have ha1 : a ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · -- a = 0: a large triple exists, contradicting the weight positivity
    have hne := chenTriplesLarge_nonempty_of_small_zero hzy hN hmN hm0 hfac ha0 hlen
    have hcard : 1 ≤ (chenTriplesLarge z y N m).card := Finset.card_pos.mpr hne
    omega
  · -- a = 1: a small triple exists, contradicting the weight positivity
    have ha1eq : a = 1 := by omega
    have hne := chenTriplesSmall_nonempty_of_small_one hzy hN hmN hm0 hfac hsqfree ha1eq hlen
    have hcard : 1 ≤ (chenTriplesSmall z y N m).card := Finset.card_pos.mpr hne
    omega

/-- The integerised weight never exceeds `2`: all correction counts are
non-negative.  This is the `w(m) ≤ 1` of the literature (route document §4.1
node A1), used in the assembly to bound the weighted sum by the count of
positive-weight elements. -/
theorem chenWeight2_le_two (z y N m : ℕ) : chenWeight2 z y N m ≤ 2 := by
  unfold chenWeight2 chenSmallCount
  have h1 : (0 : ℤ) ≤ ((chenTriplesSmall z y N m).card : ℤ) := by omega
  have h2 : (0 : ℤ) ≤ ((chenTriplesLarge z y N m).card : ℤ) := by omega
  have h3 : (0 : ℤ) ≤ (((m.primeFactors.filter fun p => z ≤ p ∧ p < y).card : ℕ) : ℤ) := by omega
  omega

/-- The same conclusion in the project's almost-prime language (route document
§3.8 — the reuse audit): positive Chen weight forces `m` to be a `P₂`, in
exactly the sense of the upper-bound track's `IsAlmostPrime` predicate. -/
theorem chenWeight2_pos_isAlmostPrime {z y N m : ℕ}
    (hzy : z ≤ y) (hN : N < z * y ^ 3)
    (hmN : m ≤ N) (hm0 : m ≠ 0)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (hsqfree : ∀ p : ℕ, p.Prime → z ≤ p → p < y → ¬ p ^ 2 ∣ m)
    (hw : 0 < chenWeight2 z y N m) :
    IsAlmostPrime 2 m :=
  ⟨hm0, chenWeight2_pos_length_le_two hzy hN hmN hm0 hfac hsqfree hw⟩

end PsiQ2
