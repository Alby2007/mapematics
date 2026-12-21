import PsiQ2.SophieGermain.LowerBound.ChenWeight
import PsiQ2.SophieGermain.LowerBound.LocalDensity

/-!
# The black-boxed analytic inputs of Chen's theorem, and the conditional chain

This module implements route document §4.1 layer C and §4.5: the analytic
inputs of the Chen-type Sophie Germain theorem as named `Prop` hypotheses in
the project's conditional style (the `SGDyadic` precedent — route document
§3.7).  Nothing here is assumed: the inputs are explicit hypotheses of the
conditional theorems, exactly as prescribed.

The input `ChenWeightedSieveInput` bundles the entire analytic content of the
proof — the linear sieve lower bound, the Bombieri–Vinogradov-type distribution
input, the switching argument, and the bound on squarefull collisions — into
the positivity of the weighted sifted sum net of the exception count.  The
missing-input inventory of route document §4.5 is exactly what a proof of this
proposition would have to supply.

The theorem `exists_prime_almostPrime_two_mul_add_one_of_chenInput` is the
chaining the spec asks for: *from the black-boxed input, infinitely many primes
`p` with `2p + 1` a `P₂`*.  Its proof uses no analytic machinery — only the
finite combinatorics of `ChenWeight.lean` (route document §4.1 node A2, the
assembly) and elementary bookkeeping.  This isolates, in machine-checked form,
exactly where the analytic inputs enter.
-/

namespace PsiQ2

open Finset Filter

/-- The squarefull-collision exceptions of the weighting argument: sifted
values divisible by the square of a prime in `[z, y)`.  These are the terms the
literature absorbs into the `O(x^{0.9})` error (route document §4.1 node A1,
§4.3 step 4).  The quantification is bounded, so membership is decidable. -/
def chenExceptions (x z y : ℕ) : Finset ℕ :=
  ((sgChenValues x).filter fun m => m.Coprime (sieveProduct z)).filter fun m =>
    ∃ p ∈ Finset.Ico z y, p.Prime ∧ p ^ 2 ∣ m

theorem mem_chenExceptions {x z y m : ℕ} :
    m ∈ chenExceptions x z y ↔
      m ∈ (sgChenValues x).filter (fun m => m.Coprime (sieveProduct z)) ∧
      ∃ p ∈ Finset.Ico z y, p.Prime ∧ p ^ 2 ∣ m := by
  unfold chenExceptions
  rw [Finset.mem_filter]

/-- The weighted sifted sum over the Chen sequence: the sum of Chen's weight
`w(m)` over the values `2p + 1` coprime to the sieve product `P(z)`.  This is
the literature's `S(ω)` assembly target (route document §4.1 node A2), with the
integerised weight halved back to its literal value. -/
noncomputable def chenWeightedSum (x z y : ℕ) : ℝ :=
  ∑ m ∈ (sgChenValues x).filter (fun m => m.Coprime (sieveProduct z)),
    (chenWeight2 z y (2 * x + 1) m : ℝ) / 2

/-- The analytic input of Chen's theorem for the Sophie Germain instance,
black-boxed in the project's conditional style (route document §4.1 layer C,
§4.5): there exist weighting parameters `z x ≤ y x` with `z x → ∞`, eventually
satisfying the numerology `2x + 1 < z·y³`, for which the weighted sifted sum
exceeds the squarefull-exception count.  In the literature the parameters are
`z = x^{1/10}`, `y = x^{1/3−ε}` and the positivity is the conclusion of the
linear sieve lower bound with the Bombieri–Vinogradov distribution input and
the switching argument — the missing inputs M1–M4 of route document §4.5. -/
def ChenWeightedSieveInput : Prop :=
  ∃ z y : ℕ → ℕ,
    (∀ x, z x ≤ y x) ∧
    (∀ᶠ x : ℕ in atTop, 2 * x + 1 < z x * (y x) ^ 3) ∧
    Filter.Tendsto z atTop atTop ∧
    ∀ᶠ x : ℕ in atTop,
      ((chenExceptions x (z x) (y x)).card : ℝ) < chenWeightedSum x (z x) (y x)

/-- The finite assembly of the weighting argument (route document §4.1 node
A2): if the weighted sum exceeds the exception count, some sifted value has
positive weight without being a squarefull exception.  Pure finite
combinatorics — the per-term bound `w(m) ≤ 1` and a cardinality comparison. -/
theorem exists_pos_weight_nonexception_of_input {x z y : ℕ}
    (hpos : ((chenExceptions x z y).card : ℝ) < chenWeightedSum x z y) :
    ∃ m ∈ (sgChenValues x).filter (fun m => m.Coprime (sieveProduct z)),
      0 < chenWeight2 z y (2 * x + 1) m ∧ m ∉ chenExceptions x z y := by
  classical
  set F := (sgChenValues x).filter (fun m => m.Coprime (sieveProduct z)) with hF
  set w : ℕ → ℝ := fun m => (chenWeight2 z y (2 * x + 1) m : ℝ) / 2 with hw
  by_contra hnone
  push_neg at hnone
  -- every positive-weight element of F is an exception
  have hsub : F.filter (fun m => 0 < w m) ⊆ chenExceptions x z y := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmF, hmpos⟩ := hm
    have hwpos : 0 < chenWeight2 z y (2 * x + 1) m := by
      rw [hw] at hmpos
      have : (0 : ℝ) < chenWeight2 z y (2 * x + 1) m / 2 := hmpos
      have h2 : (0 : ℝ) < (chenWeight2 z y (2 * x + 1) m : ℝ) := by linarith
      exact_mod_cast h2
    exact hnone m hmF hwpos
  -- per-term bound: w(m) ≤ the 0/1 indicator of positivity
  have hterm : ∀ m ∈ F, w m ≤ (if 0 < w m then (1 : ℝ) else 0) := by
    intro m _hm
    by_cases hcase : 0 < w m
    · rw [if_pos hcase]
      rw [hw]
      have hle : chenWeight2 z y (2 * x + 1) m ≤ 2 := chenWeight2_le_two z y (2 * x + 1) m
      have hle2 : ((chenWeight2 z y (2 * x + 1) m : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith
    · rw [if_neg hcase]
      exact not_lt.mp hcase
  -- the sum chain: weighted sum ≤ positive count ≤ exception count
  have hsumle : (∑ m ∈ F, w m) ≤ ((F.filter fun m => 0 < w m).card : ℝ) := by
    calc ∑ m ∈ F, w m ≤ ∑ m ∈ F, (if 0 < w m then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
      _ = ((F.filter fun m => 0 < w m).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
  have hcardle : ((F.filter fun m => 0 < w m).card : ℝ) ≤
      ((chenExceptions x z y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  -- the chain contradicts the input positivity
  unfold chenWeightedSum at hpos
  rw [← hF] at hpos
  have hwdef : (∑ m ∈ F, (chenWeight2 z y (2 * x + 1) m : ℝ) / 2) = ∑ m ∈ F, w m := rfl
  rw [hwdef] at hpos
  linarith

/-- The chaining theorem (route document §4.1, the assembly of layers A and C):
the black-boxed analytic input implies infinitely many primes `p` with `2p + 1`
a `P₂` — stated in unboundedness form.  The proof uses no analytic machinery:
the finite combinatorial weighting theorem does all the work, exactly as the
route document's isolation of the analytic boundary describes. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_chenInput
    (h : ChenWeightedSieveInput) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  obtain ⟨z, y, hzy, hnum, hzten, hpos⟩ := h
  have hzgrow : ∀ᶠ x : ℕ in atTop, 2 * P₀ + 2 ≤ z x :=
    hzten.eventually_ge_atTop (2 * P₀ + 2)
  have hall : ∀ᶠ x : ℕ in atTop,
      (2 * x + 1 < z x * (y x) ^ 3) ∧
      ((chenExceptions x (z x) (y x)).card : ℝ) < chenWeightedSum x (z x) (y x) ∧
      2 * P₀ + 2 ≤ z x := by
    filter_upwards [hnum, hpos, hzgrow] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨x, hnumx, hposx, hzx⟩ := hall.exists
  -- the finite assembly yields a positive-weight non-exceptional value
  obtain ⟨m, hmF, hmw, hmne⟩ := exists_pos_weight_nonexception_of_input hposx
  rw [Finset.mem_filter] at hmF
  obtain ⟨hmval, hmcop⟩ := hmF
  -- the value is `2p + 1` for a prime `p ≤ x`
  have hmvalcopy := hmval
  have hmval2 : m ∈ ((Finset.Icc 1 x).filter Nat.Prime).image (fun p => 2 * p + 1) := hmval
  rw [Finset.mem_image] at hmval2
  obtain ⟨p, hpmem, hpeq⟩ := hmval2
  rw [Finset.mem_filter, Finset.mem_Icc] at hpmem
  obtain ⟨⟨hp1, hpx⟩, hpprime⟩ := hpmem
  -- the numerology hypotheses of the finite weighting theorem
  have hm0 : m ≠ 0 := by omega
  have hmN : m ≤ 2 * x + 1 := by omega
  have hfac : ∀ q : ℕ, q.Prime → q ∣ m → z x ≤ q := by
    intro q hqprime hqdvd
    by_contra hlt
    have hqlt : q < z x := Nat.lt_of_not_ge hlt
    exact (coprime_sieveProduct_iff.mp hmcop) q hqprime hqlt hqdvd
  have hsqfree : ∀ q : ℕ, q.Prime → z x ≤ q → q < y x → ¬ q ^ 2 ∣ m := by
    intro q hqprime hqz hqy hqsq
    apply hmne
    rw [mem_chenExceptions]
    have hmemF : m ∈ (sgChenValues x).filter (fun m => m.Coprime (sieveProduct (z x))) :=
      Finset.mem_filter.mpr ⟨hmvalcopy, hmcop⟩
    refine ⟨hmemF, q, ?_, hqprime, hqsq⟩
    rw [Finset.mem_Ico]
    exact ⟨hqz, hqy⟩
  -- the finite combinatorial heart does the work
  have halm : IsAlmostPrime 2 m :=
    chenWeight2_pos_isAlmostPrime (hzy x) hnumx hmN hm0 hfac hsqfree hmw
  -- the prime witness is large because every prime factor of m is at least z x
  have hm1 : m ≠ 1 := by omega
  obtain ⟨q, hqprime0, hqdvd⟩ := Nat.exists_prime_and_dvd hm1
  have hqprime : q.Prime := hqprime0
  have hqz : z x ≤ q := hfac q hqprime hqdvd
  have hqm : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqdvd
  refine ⟨p, ?_, hpprime, ?_⟩
  · omega
  · rw [hpeq]
    exact halm

end PsiQ2
