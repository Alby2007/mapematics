import PsiQ2.SophieGermain.LowerBound.ChenDecomposition

/-!
# The exception bound, unconditionally (Brief 48, WS4 item 2)

**This is the brief's one unconditional theorem.** The squarefull exceptions
of the Chen argument — sifted values `2p+1` divisible by `q²` for a prime
`q ∈ [z, y)` — are few, by elementary counting alone: no prime distribution
input enters because primality is dropped before counting. The theorem
preserves the precise domain and exceptional set of the Chen argument: it is a
bound on `chenExceptions x z y` itself, not on a convenient superset — the
superset relaxations (dropping coprimality, dropping primality of `p`,
enlarging primes to all integers) appear only inside the proof, each in the
correct direction, and are documented in `docs/sg_chen_bridge.md` §4.

The proof chain, all elementary:

1. union bound over the witness primes `q`;
2. per `q`: the values divisible by `q²` are a subset of the integers of
   `[1, 2x+1]` divisible by `q²`, counted exactly by `⌊(2x+1)/q²⌋`;
3. the prime sum enlarges to all integers of `[z, y)`;
4. the finite telescoping `Σ 1/n² ≤ Σ (1/(n−1) − 1/n) ≤ 1/(z−1)`.

At the literature parameters `z = x^{1/10}`, `y = x^{1/3−ε}` the bound is
`(2x+1)/(z−1) = O(x^{0.9})`-scale — matching the paper's one-sentence
assertion, as verified in the design document §4.4.
-/

namespace PsiQ2

open Finset

/-- The per-prime exception slice: exceptions whose witness prime is `q` —
a subset relationship needed only in the proof, never a relaxation of the
theorem statement. -/
private def chenExceptionSlice (x z y q : ℕ) : Finset ℕ :=
  (chenExceptions x z y).filter fun m => q ^ 2 ∣ m

/-- The exceptions are covered by the slices over the primes of `[z, y)` —
the union-bound comparison. -/
theorem chenExceptions_subset_biUnion (x z y : ℕ) :
    chenExceptions x z y ⊆
      ((Finset.Ico z y).filter Nat.Prime).biUnion (chenExceptionSlice x z y) := by
  intro m hm
  have hmcopy := hm
  rw [mem_chenExceptions] at hm
  obtain ⟨hmF, q, hqmem, hqprime, hqsq⟩ := hm
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨hqmem, hqprime⟩
  · unfold chenExceptionSlice
    rw [Finset.mem_filter]
    exact ⟨hmcopy, hqsq⟩

/-- Each slice is bounded by the multiples of `q²` among the values, dropping
the coprimality restriction — correct direction, documented. -/
theorem chenExceptionSlice_card_le_values (x z y q : ℕ) :
    (chenExceptionSlice x z y q).card ≤
      ((sgChenValues x).filter fun m => q ^ 2 ∣ m).card := by
  apply Finset.card_le_card
  intro m hm
  unfold chenExceptionSlice at hm
  rw [Finset.mem_filter, mem_chenExceptions, Finset.mem_filter] at hm
  rw [Finset.mem_filter]
  obtain ⟨⟨⟨hmval, -⟩, -⟩, hqsq⟩ := hm
  exact ⟨hmval, hqsq⟩

/-- The values divisible by `q²` are at most the integers of `[1, 2x+1]`
divisible by `q²` — dropping primality of the parametrizing prime, correct
direction, documented. -/
theorem chenValues_filter_card_le_interval (x q : ℕ) :
    ((sgChenValues x).filter fun m => q ^ 2 ∣ m).card ≤
      ((Finset.Ioc 0 (2 * x + 1)).filter fun m => q ^ 2 ∣ m).card := by
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  rw [Finset.mem_filter, Finset.mem_Ioc]
  obtain ⟨hmval, hqsq⟩ := hm
  have hvalcopy := hmval
  unfold sgChenValues at hvalcopy
  rw [Finset.mem_image] at hvalcopy
  obtain ⟨p, hp, hpeq⟩ := hvalcopy
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  refine ⟨⟨?_, ?_⟩, hqsq⟩ <;> omega

/-- **The exact interval count**: multiples of `q²` in `[1, 2x+1]`, counted
by the floor — mathlib's `Nat.Ioc_filter_dvd_card_eq_div` verbatim. -/
theorem chenInterval_count (x q : ℕ) :
    ((Finset.Ioc 0 (2 * x + 1)).filter fun m => q ^ 2 ∣ m).card =
      (2 * x + 1) / q ^ 2 :=
  Nat.Ioc_filter_dvd_card_eq_div (2 * x + 1) (q ^ 2)

/-- **The union-bound assembly, integer form**: the exception count is at
most the sum over witness primes of the floor counts. Unconditional. -/
theorem chenExceptions_card_le_sum_div (x z y : ℕ) :
    (chenExceptions x z y).card ≤
      ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (2 * x + 1) / q ^ 2 := by
  calc (chenExceptions x z y).card
      ≤ (((Finset.Ico z y).filter Nat.Prime).biUnion (chenExceptionSlice x z y)).card :=
        Finset.card_le_card (chenExceptions_subset_biUnion x z y)
    _ ≤ ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (chenExceptionSlice x z y q).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
          ((sgChenValues x).filter fun m => q ^ 2 ∣ m).card := by
        apply Finset.sum_le_sum
        intro q _
        exact chenExceptionSlice_card_le_values x z y q
    _ ≤ ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
          ((Finset.Ioc 0 (2 * x + 1)).filter fun m => q ^ 2 ∣ m).card := by
        apply Finset.sum_le_sum
        intro q _
        exact chenValues_filter_card_le_interval x q
    _ = ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (2 * x + 1) / q ^ 2 := by
        apply Finset.sum_congr rfl
        intro q _
        exact chenInterval_count x q

/-- The prime-indexed floor sum enlarges to all integers of `[z, y)`, in its
real-valued reciprocal-square form. The enlargement direction is correct —
primes are a subset — and documented as one of the relaxations of the proof
(never of the theorem statement). -/
theorem sum_prime_inv_sq_le (z y : ℕ) :
    ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / q ^ 2 ≤
      ∑ n ∈ Finset.Ico z y, (1 : ℝ) / n ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro n _ _
    positivity

/-- The interval reindexing `Ico z y = Ioc (z−1) (y−1)` for positive `z`. -/
theorem ico_eq_Ioc_pred (z y : ℕ) (hz : 1 ≤ z) :
    Finset.Ico z y = Finset.Ioc (z - 1) (y - 1) := by
  ext n
  rw [Finset.mem_Ico, Finset.mem_Ioc]
  omega

/-- **The exception bound, unconditional** — the brief's one unconditional
theorem. The count of the squarefull exceptions of the Chen argument, in the
precise domain and with the precise exceptional set of the argument, is at
most `(2x+1)/(z−1)`. At the literature parameters `z = x^{1/10}` this is the
`O(x^{0.9})` of [MS2017] §A.2 — machine-checked here with every inequality of
the paper verification (`docs/sg_chen_bridge.md` §4) and no analytic input
whatsoever: primality is dropped before counting, the prime sum is enlarged
to all integers, and the telescoping is finite. -/
theorem chenExceptions_card_le (x z y : ℕ) (hz : 2 ≤ z) :
    ((chenExceptions x z y).card : ℝ) ≤ (2 * x + 1) / ((z : ℝ) - 1) := by
  classical
  -- the cast conversion used throughout: z ≥ 2, so ↑(z−1) = ↑z − 1 in ℝ
  have hz1nat : 0 < z - 1 := by omega
  have hcastconv : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ z)]
    norm_num
  have hzpos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast hz1nat
  -- step 1: the integer union bound, cast into ℝ and relaxed termwise
  have hstep1 := chenExceptions_card_le_sum_div x z y
  have hcast : ((chenExceptions x z y).card : ℝ) ≤
      ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (((2 * x + 1) / q ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hstep1
  have hterm : ∀ q ∈ (Finset.Ico z y).filter Nat.Prime,
      (((2 * x + 1) / q ^ 2 : ℕ) : ℝ) ≤ (2 * x + 1 : ℝ) / q ^ 2 := by
    intro q _
    refine le_trans (@Nat.cast_div_le ℝ _ _ _ (2 * x + 1) (q ^ 2)) ?_
    apply le_of_eq
    push_cast
    ring
  have hstep2 : ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (((2 * x + 1) / q ^ 2 : ℕ) : ℝ) ≤
      ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (2 * x + 1 : ℝ) / q ^ 2 := by
    exact Finset.sum_le_sum hterm
  -- step 2: factor out `(2x+1)`
  have hfactor : ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (2 * x + 1 : ℝ) / q ^ 2 =
      (2 * x + 1 : ℝ) * ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / q ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  -- step 3: enlarge and telescope
  have henlarge := sum_prime_inv_sq_le z y
  have htele : ∑ n ∈ Finset.Ico z y, (1 : ℝ) / n ^ 2 ≤ 1 / ((z - 1 : ℕ) : ℝ) := by
    by_cases hzy : z ≤ y
    · rw [ico_eq_Ioc_pred z y (by omega)]
      have hz1 : z - 1 ≠ 0 := by omega
      have h : ∑ i ∈ Finset.Ioc (z - 1) (y - 1), ((i : ℝ) ^ 2)⁻¹ ≤
          ((z - 1 : ℕ) : ℝ)⁻¹ - ((y - 1 : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub hz1 (by omega)
      have hsub : ((z - 1 : ℕ) : ℝ)⁻¹ - ((y - 1 : ℕ) : ℝ)⁻¹ ≤
          1 / ((z - 1 : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((y - 1 : ℕ) : ℝ)⁻¹ := by positivity
        rw [one_div]
        linarith
      refine le_trans (le_trans ?_ h) hsub
      apply Finset.sum_le_sum
      intro n _
      rw [one_div]
    · rw [Finset.Ico_eq_empty_of_le (by omega)]
      simp
  -- step 4: assemble
  have hpos : (0 : ℝ) ≤ 2 * x + 1 := by positivity
  have htele' : ∑ n ∈ Finset.Ico z y, (1 : ℝ) / n ^ 2 ≤ 1 / ((z : ℝ) - 1) := by
    rw [← hcastconv]
    exact htele
  calc ((chenExceptions x z y).card : ℝ)
      ≤ ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (((2 * x + 1) / q ^ 2 : ℕ) : ℝ) := hcast
    _ ≤ ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (2 * x + 1 : ℝ) / q ^ 2 := hstep2
    _ = (2 * x + 1 : ℝ) * ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / q ^ 2 := hfactor
    _ ≤ (2 * x + 1 : ℝ) * ∑ n ∈ Finset.Ico z y, (1 : ℝ) / n ^ 2 := by
        apply mul_le_mul_of_nonneg_left henlarge hpos
    _ ≤ (2 * x + 1 : ℝ) * (1 / ((z : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left htele' hpos
    _ = (2 * x + 1 : ℝ) / ((z : ℝ) - 1) := by ring

end PsiQ2
