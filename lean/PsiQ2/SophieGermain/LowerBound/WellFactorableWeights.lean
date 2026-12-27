import PsiQ2.SophieGermain.LowerBound.WellFactorableHalf

/-!
# The well-factorable form of the distribution hypothesis (Brief 113, WS1–WS2)

`wellFactorableLevelBounded_obligation θ` (`WellFactorableHypBounded.lean`, the hypothesis `H₁`)
asks for arbitrary bounded coefficients `a`, `b` at **one** split chosen in advance. This file adds
`wellFactorableWeights_obligation θ` (the hypothesis `H₂`, candidate C2b of notes §66.1), which
quantifies over **weights** `λ` that factor as `λ(d) = Σ_{mn = d} a_m b_n` at **every** split
in a window, and bounds the single sum `Σ_d λ(d) r(𝒜_x, d)`. This is the shape of Bombieri–
Friedlander–Iwaniec's definition of a well-factorable weight (Acta Math. 156 (1986), p. 208),
where a weight factors at every `Q₁Q₂ = Q`. `H₁` implies `H₂` (`wellFactorableWeights_of_bounded`).

**The conventions.** The coefficients are Iwaniec's class `IwaniecCoeff` (support on squarefree,
odd, `z`-smooth `m`, `|a_m| ⩽ 1`), with the lengths `⌈x^μ⌉` and `⌈x^{t−μ}⌉`, `t = θ − ε`, as in
`H₁`; the product runs over coprime pairs. The window is `τ ⩽ μ ⩽ t − τ`, with `τ` chosen by the
hypothesis (existentially, as `H₁` chooses `μ`): the sieve's own pieces carry a pre-sifting factor
`D^ε` and the primes below `w` in the `m` variable, so they factor only when `μ` is not too small.
So `H₂` is stated for a class slightly **larger** than the weights that factor at every split of
BFI's definition (any `μ ∈ (0, t)`); it is not implied by a theorem for BFI's class.

**Status.** `H₂` is **open at `θ = 29/50`**. It follows from `H₁` (so it is no stronger), and it is
true for `θ ⩽ 1/2` (Brief 112's witness). The fixed-class analogue is Bombieri–Friedlander–
Iwaniec Theorem 10 (p. 209), level `x^{4/7−ε}`; `29/50 > 4/7`, and the class here is `−2̄ (mod q)`
for the modulus `q` of the sum, not a fixed class. Nothing here is proved at `29/50`, and nothing
here is evidence toward the Sophie Germain conjecture.
-/

namespace PsiQ2

open Finset WellFactorableHyp

namespace WellFactorableWeights

/-- **The factored weight** `d ↦ Σ_{m < M} Σ_{n < N, (m, n) = 1, mn = d} a_m b_n`. -/
noncomputable def factoredWeight (M N : ℕ) (a b : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ range M, ∑ n ∈ (range N).filter (fun n => Nat.Coprime m n),
    if m * n = d then a m * b n else 0

/-- **A weight well factorable at level exponent `t`, margin `τ`, sifting limit `z`**: for every
split exponent `μ ∈ [τ, t − τ]` there are coefficients `a`, `b` with Iwaniec's conditions at the
lengths `⌈x^μ⌉`, `⌈x^{t−μ}⌉` such that `λ` is their factored weight. -/
def WellFactorableAt (x : ℕ) (t τ z : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∀ μ : ℝ, τ ≤ μ → μ ≤ t - τ → ∃ a b : ℕ → ℝ,
    IwaniecCoeff z ⌈(x : ℝ) ^ μ⌉₊ a ∧ IwaniecCoeff z ⌈(x : ℝ) ^ (t - μ)⌉₊ b ∧
    ∀ d, lam d = factoredWeight ⌈(x : ℝ) ^ μ⌉₊ ⌈(x : ℝ) ^ (t - μ)⌉₊ a b d

/-- Summing a factored weight against `R` over `d < D` gives the bilinear sum, when every product
`mn` of the ranges is below `D`. -/
theorem sum_factoredWeight {M N D : ℕ} (a b : ℕ → ℝ) (R : ℕ → ℝ)
    (h : ∀ m < M, ∀ n < N, m * n < D) :
    ∑ d ∈ range D, factoredWeight M N a b d * R d =
      ∑ m ∈ range M, ∑ n ∈ (range N).filter (fun n => Nat.Coprime m n),
        a m * b n * R (m * n) := by
  unfold factoredWeight
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hmn : m * n < D := h m (mem_range.mp hm) n (mem_range.mp (mem_filter.mp hn).1)
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq (range D) (m * n)]
  simp [mem_range, hmn]

/-- The ranges `m < ⌈x^μ⌉`, `n < ⌈x^{t−μ}⌉` have products below `⌈x^t⌉`. -/
theorem mul_lt_ceil {x : ℕ} (hx : 1 ≤ x) (t μ : ℝ) {m n : ℕ} (hm : m < ⌈(x : ℝ) ^ μ⌉₊)
    (hn : n < ⌈(x : ℝ) ^ (t - μ)⌉₊) : m * n < ⌈(x : ℝ) ^ t⌉₊ := by
  have hxp : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 := Nat.lt_ceil.mp hm
  have h2 := Nat.lt_ceil.mp hn
  refine Nat.lt_ceil.mpr ?_
  push_cast
  calc ((m : ℝ) * n) < (x : ℝ) ^ μ * (x : ℝ) ^ (t - μ) :=
        mul_lt_mul'' h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = (x : ℝ) ^ t := by rw [← Real.rpow_add hxp]; congr 1; ring

/-- For a weight factored at the split `μ`, the sum over `d < ⌈x^t⌉` is the bilinear remainder. -/
theorem sum_factored_eq_bilinear {x : ℕ} (hx : 1 ≤ x) (t μ : ℝ) (a b : ℕ → ℝ) :
    ∑ d ∈ range ⌈(x : ℝ) ^ t⌉₊,
        factoredWeight ⌈(x : ℝ) ^ μ⌉₊ ⌈(x : ℝ) ^ (t - μ)⌉₊ a b d * msRemainder x d =
      bilinearRemainder x ⌈(x : ℝ) ^ μ⌉₊ ⌈(x : ℝ) ^ (t - μ)⌉₊ a b :=
  sum_factoredWeight a b (msRemainder x) fun _ hm _ hn => mul_lt_ceil hx t μ hm hn

end WellFactorableWeights

open WellFactorableWeights

/-- **OBLIGATION (open at `29/50`): the well-factorable-weights form `H₂` of the distribution
hypothesis** (candidate C2b of notes §66.1). For every `0 < ε < θ` there is a margin
`0 < τ ⩽ (θ − ε)/2` such that for every `A > 0`, eventually in `x`, for every sifting limit
`z ⩽ x^{(θ−ε)/2}` and every weight `λ` well factorable at level exponent `θ − ε` with margin `τ`
(`WellFactorableAt`: `λ(d) = Σ_{mn = d} a_m b_n` at every split `μ ∈ [τ, θ − ε − τ]`, the
coefficients satisfying `IwaniecCoeff` at the lengths `⌈x^μ⌉`, `⌈x^{θ−ε−μ}⌉`),
`|Σ_{d < ⌈x^{θ−ε}⌉} λ(d) r(𝒜_x, d)| ⩽ C·msLogWeightSum x/(log x)^A`.

**Where it comes from.** Bombieri–Friedlander–Iwaniec, Acta Math. 156 (1986), p. 208 (the
definition of a well-factorable weight) and p. 209, Theorem 10 (level `x^{4/7−ε}`, for a fixed
class). `H₁` (`wellFactorableLevelBounded_obligation`) implies `H₂`
(`wellFactorableWeights_of_bounded`).

**Open.** The fixed-class analogue is known at level `4/7`, and `29/50 > 4/7`; the class here
is `−2̄ (mod q)`, which depends on the modulus. **No proof is known to us.** The window margin `τ`
makes the class slightly larger than BFI's. Not evidence toward the Sophie Germain conjecture. -/
def wellFactorableWeights_obligation (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < θ → ∃ τ : ℝ, 0 < τ ∧ τ ≤ (θ - ε) / 2 ∧
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ z : ℝ, z ≤ (x : ℝ) ^ ((θ - ε) / 2) →
      ∀ lam : ℕ → ℝ, WellFactorableAt x (θ - ε) τ z lam →
        |∑ d ∈ range ⌈(x : ℝ) ^ (θ - ε)⌉₊, lam d * msRemainder x d| ≤
          C * msLogWeightSum x / Real.log x ^ A

/-- **`H₁` implies `H₂`.** Take the margin `τ = min(μ, θ − ε − μ)` for `H₁`'s split exponent `μ`;
a well-factorable weight factors at `μ`, and its sum is the bilinear remainder `H₁` bounds. -/
theorem wellFactorableWeights_of_bounded {θ : ℝ}
    (h : wellFactorableLevelBounded_obligation θ) : wellFactorableWeights_obligation θ := by
  intro ε hε hεθ
  obtain ⟨μ, hμ0, hμθ, hA⟩ := h ε hε hεθ
  refine ⟨min μ (θ - ε - μ), lt_min hμ0 (by linarith), ?_, fun A hA0 => ?_⟩
  · have h1 := min_le_left μ (θ - ε - μ)
    have h2 := min_le_right μ (θ - ε - μ)
    linarith
  obtain ⟨C, hC, x₀, hx₀⟩ := hA A hA0
  refine ⟨C, hC, max x₀ 1, fun x hx z hz lam hlam => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxx : x₀ ≤ x := (le_max_left _ _).trans hx
  obtain ⟨a, b, ha, hb, hl⟩ := hlam μ (min_le_left _ _)
    (by have := min_le_right μ (θ - ε - μ); linarith)
  rw [sum_congr rfl fun d _ => by rw [hl d], sum_factored_eq_bilinear hx1 (θ - ε) μ a b]
  exact hx₀ x hxx z hz a b ha hb

/-- **`H₂` holds for `θ ⩽ 1/2`**, by `H₁` there (Brief 112). The side condition `θ ⩽ 1/2` is part
of the statement: this says nothing at `29/50`. -/
theorem wellFactorableWeights_of_le_half {θ : ℝ} (hθ : θ ≤ 1 / 2) :
    wellFactorableWeights_obligation θ :=
  wellFactorableWeights_of_bounded (wellFactorableLevelBounded_of_le_half hθ)

end PsiQ2
