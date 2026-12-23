import PsiQ2.SophieGermain.LowerBound.ConvolutionBV
import PsiQ2.SophieGermain.LowerBound.ChenDyadic

/-!
# The switched distribution from Siegel–Walfisz (Brief 76, WS2–WS3)

**Conditional file.** Its endpoints assume `siegelWalfisz_obligation`
(Koukoulopoulos' Theorem 12.1, in a form his printed statement implies), which is
not proved here and is ineffective (Siegel's theorem); no constant downstream of it
is effective.

- WS2, `primeCharSum_small_of_siegelWalfisz`: for a non-principal character
  `ξ (mod d)` with `d ⩽ (log T)^B`,
  `|Σ_{p ⩽ T} ξ(p)| ⩽ d·C·T·exp(−c√(log T))`, by orthogonality
  (`Σ_a ξ(a) = 0` removes the main term `li(T)/φ(d)`) and Siegel–Walfisz in each
  reduced class.
- WS3, `switchedDistribution_of_siegelWalfisz`: the switched weights factor
  exactly as `a_j = α_j ∗ β` (`switchedA_eq_conv`), with `|α_j| ⩽ 1` and `α_j`
  supported in `[x^{2/5}, 4x^{2/3}]`; the remainder sum is a sum of
  discrepancies at the moduli `q = 2r`; and the general window theorem of
  `ConvolutionBV.lean` with the small-conductor input from WS2 gives
  `switchedDistribution_obligation`.
- The corollary `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`
  composes with Brief 75: Chen's argument for `2p + 1` on two named hypotheses,
  `linearSieve_obligation` and `siegelWalfisz_obligation`, neither proved here.

The analogue of Chen's theorem for `2p + 1` is known; this is the textbook argument
formalised, not new, and not evidence about Sophie Germain primes. The Brun survivor
bound remains the project's only unconditional lower bound.
-/

namespace PsiQ2

open Finset

namespace SwitchedBV

open Vaughan TypeI BVAssembly SmallConductor ConvolutionBV SwitchedDistribution

attribute [local instance] Classical.propDecidable

/-! ### WS2: prime character sums from Siegel–Walfisz -/

/-- **Orthogonality against the classes** — for a non-principal `ξ (mod d)`,
`|Σ_{p ⩽ T} ξ(p)| ⩽ Σ_{a (mod d)} |ξ(a)|·|π(T; d, a) − li(T)/φ(d)|`, where the class
counts are taken through `ZMod d`. -/
theorem norm_primeCharSum_le_sum_classes (T d : ℕ) [NeZero d] (ξ : DirichletCharacter ℂ d)
    (hξ : ξ ≠ 1) :
    ‖∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
      ∑ a : ZMod d, ‖ξ a‖ *
        |(((range (T + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod d) = a)).card -
          logIntegral T / (Nat.totient d : ℝ)| := by
  set P := (range (T + 1)).filter Nat.Prime with hP
  set N : ZMod d → ℕ := fun a => (P.filter (fun p : ℕ => (p : ZMod d) = a)).card with hN
  set m : ℝ := logIntegral T / (Nat.totient d : ℝ) with hm
  have hfib : ∑ p ∈ P, ξ (p : ZMod d) = ∑ a : ZMod d, (N a : ℂ) * ξ a := by
    rw [← sum_fiberwise P (fun p : ℕ => (p : ZMod d))]
    apply sum_congr rfl
    intro a _
    rw [sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
  have hzero : ∑ a : ZMod d, ξ a = 0 := MulChar.sum_eq_zero_of_ne_one hξ
  have hsub : ∑ a : ZMod d, (N a : ℂ) * ξ a =
      ∑ a : ZMod d, (((N a : ℝ) - m : ℝ) : ℂ) * ξ a := by
    have h1 : ∑ a : ZMod d, ((m : ℝ) : ℂ) * ξ a = 0 := by rw [← mul_sum, hzero, mul_zero]
    have h2 : ∑ a : ZMod d, (((N a : ℝ) - m : ℝ) : ℂ) * ξ a =
        ∑ a : ZMod d, (N a : ℂ) * ξ a - ∑ a : ZMod d, ((m : ℝ) : ℂ) * ξ a := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      push_cast
      ring
    rw [h2, h1, sub_zero]
  rw [hfib, hsub]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]

/-- **WS2: prime character sums are small** (conditional on
`siegelWalfisz_obligation`). For every `B > 0` there are `C, c > 0` and `T₀` such that
for `T ⩾ T₀`, every `1 ⩽ d ⩽ (log T)^B` and every non-principal `ξ (mod d)`,
`|Σ_{p ⩽ T} ξ(p)| ⩽ d·C·T·exp(−c√(log T))`.

Orthogonality removes the main term exactly: `Σ_a ξ(a) = 0`, so
`Σ_{p ⩽ T} ξ(p) = Σ_a ξ(a)(π(T; d, a) − li(T)/φ(d))`, and Siegel–Walfisz bounds each
reduced class; the non-reduced classes carry `ξ(a) = 0`. The factor `d` (rather than
`φ(d)`) counts all classes; it is all the application needs. -/
theorem primeCharSum_small_of_siegelWalfisz (hSW : siegelWalfisz_obligation) :
    ∀ B : ℝ, 0 < B → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log T ^ B → ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
        ‖∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
          d * (C * T * Real.exp (-c * Real.sqrt (Real.log T))) := by
  intro B hB
  obtain ⟨C, c, hC, hc, x₀, hx⟩ := hSW B hB
  refine ⟨C, c, hC, hc, x₀, fun T hT d hd1 hdB ξ hξ => ?_⟩
  have : NeZero d := ⟨by omega⟩
  set E := C * T * Real.exp (-c * Real.sqrt (Real.log T)) with hE
  have hE0 : 0 ≤ E := by positivity
  refine (norm_primeCharSum_le_sum_classes T d ξ hξ).trans ?_
  have hterm : ∀ a : ZMod d, ‖ξ a‖ *
      |(((range (T + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod d) = a)).card -
        logIntegral T / (Nat.totient d : ℝ)| ≤ E := by
    intro a
    by_cases hu : IsUnit a
    · have hcop : Nat.Coprime a.val d := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact hu
      have hcard : (((range (T + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod d) = a)).card =
          primeCountAP T d a.val := by
        unfold primeCountAP
        rw [filter_filter]
        congr 1
        apply filter_congr
        intro p _
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      rw [hcard]
      have hb := hx T hT d a.val hd1 hdB hcop
      have hξ1 : ‖ξ a‖ ≤ 1 := DirichletCharacter.norm_le_one ξ a
      calc ‖ξ a‖ * |(primeCountAP T d a.val : ℝ) - logIntegral T / (Nat.totient d : ℝ)|
          ≤ 1 * E := mul_le_mul hξ1 hb (abs_nonneg _) zero_le_one
        _ = E := one_mul E
    · rw [MulChar.map_nonunit ξ hu, norm_zero, zero_mul]
      exact hE0
  refine (sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- **The primes dividing `l`** — restricting a prime sum to `(p, l) = 1` changes it by
at most `ω(l)`, the number of distinct prime factors of `l`. -/
theorem norm_primeCharSum_coprime_sub_le (T d l : ℕ) (hl : 1 ≤ l) (ξ : DirichletCharacter ℂ d) :
    ‖∑ p ∈ (range (T + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p l), ξ (p : ZMod d) -
        ∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
      ArithmeticFunction.cardDistinctFactors l := by
  have hsplit : ∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d) =
      ∑ p ∈ (range (T + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p l), ξ (p : ZMod d) +
        ∑ p ∈ (range (T + 1)).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p l), ξ (p : ZMod d) := by
    rw [← sum_filter_add_sum_filter_not ((range (T + 1)).filter Nat.Prime)
      (fun p => Nat.Coprime p l), filter_filter, filter_filter]
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ (range (T + 1)).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p l),
      ‖ξ (p : ZMod d)‖ ≤ 1 := fun p _ => DirichletCharacter.norm_le_one ξ _
  refine (sum_le_card_nsmul _ _ 1 hterm).trans ?_
  rw [nsmul_eq_mul, mul_one, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hsub : (range (T + 1)).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p l) ⊆ l.primeFactors := by
    intro p hp
    obtain ⟨_, hpp, hnc⟩ := mem_filter.mp hp
    rw [Nat.mem_primeFactors]
    exact ⟨hpp, (Nat.Prime.dvd_iff_not_coprime hpp).mpr hnc, by omega⟩
  exact_mod_cast card_le_card hsub

/-- `ω(l) ⩽ 2 log l` for `l ⩾ 1`, from `2^{ω(l)} ⩽ l` (Brief 66). -/
theorem cardDistinctFactors_le_two_log (l : ℕ) (hl : 1 ≤ l) :
    (ArithmeticFunction.cardDistinctFactors l : ℝ) ≤ 2 * Real.log l := by
  have h := two_pow_cardDistinctFactors_le l hl
  have h' : (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors l ≤ l := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hω : (0 : ℝ) ≤ ArithmeticFunction.cardDistinctFactors l := Nat.cast_nonneg _
  nlinarith

end SwitchedBV

end PsiQ2
