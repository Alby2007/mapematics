import PsiQ2.SophieGermain.LowerBound.ConvolutionBV
import PsiQ2.SophieGermain.LowerBound.ChenDyadic
import PsiQ2.SophieGermain.LowerBound.MoebiusProgressions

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

/-! ### WS3: the factorisation `a_j = α_j ∗ β` -/

/-- The constraints on the pair `(p₁, p₂)` of a triple of `T_j`. -/
def pairOK (j : Fin 2) (x p₁ p₂ : ℕ) : Prop :=
  p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ ^ 2 ≤ NS x ∧
    (if j = 0 then zN x ≤ p₁ ∧ p₁ < yN x ∧ yN x ≤ p₂ else yN x ≤ p₁ ∧ p₁ ≤ p₂)

/-- The pairs `(p₁, p₂)` with product `k` satisfying the constraints of `T_j`. -/
noncomputable def switchedPairs (j : Fin 2) (x k : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 0 k) ×ˢ (Icc 0 k)).filter fun t => t.1 * t.2 = k ∧ pairOK j x t.1 t.2

/-- `α_j(k)`: the number of admissible pairs `(p₁, p₂)` with `p₁p₂ = k`. -/
noncomputable def switchedAlpha (j : Fin 2) (x k : ℕ) : ℂ := ((switchedPairs j x k).card : ℂ)

/-- `β(n) = 1` for a prime `n ⩾ z`, else `0`. -/
noncomputable def switchedBeta (x n : ℕ) : ℂ := if n.Prime ∧ zN x ≤ n then 1 else 0

theorem mem_switchedPairs {j : Fin 2} {x k p₁ p₂ : ℕ} :
    (p₁, p₂) ∈ switchedPairs j x k ↔ p₁ * p₂ = k ∧ pairOK j x p₁ p₂ := by
  unfold switchedPairs
  simp only [mem_filter, mem_product, mem_Icc, zero_le, true_and]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨hk, hok⟩
    have h1 := hok.1.pos
    have h2 := hok.2.1.pos
    refine ⟨⟨?_, ?_⟩, hk, hok⟩
    · rw [← hk]; exact Nat.le_mul_of_pos_right _ h2
    · rw [← hk]; exact Nat.le_mul_of_pos_left _ h1

/-- `z ⩽ y` for `x ⩾ 1`. -/
theorem zN_le_yN {x : ℕ} (hx : 1 ≤ x) : zN x ≤ yN x := by
  unfold zN yN
  apply Nat.ceil_mono
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
  norm_num

/-- In both cases the pair is ordered and both factors are at least `z`. -/
theorem pairOK_bounds {j : Fin 2} {x p₁ p₂ : ℕ} (hx : 1 ≤ x) (h : pairOK j x p₁ p₂) :
    p₁ ≤ p₂ ∧ zN x ≤ p₁ ∧ yN x ≤ p₂ := by
  obtain ⟨-, -, -, hj⟩ := h
  have hzy := zN_le_yN hx
  by_cases hj0 : j = 0
  · rw [ite_eq_left hj0] at hj
    -- the `if` is resolved through `if_pos`-free rewriting
    exact ⟨by omega, hj.1, hj.2.2⟩
  · rw [ite_eq_right hj0] at hj
    exact ⟨hj.2, hzy.trans hj.1, hj.1.trans hj.2⟩

theorem mem_switchedTriples_iff_pair {j : Fin 2} {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriples j x m ↔
      p₁ * p₂ * p₃ = m ∧ pairOK j x p₁ p₂ ∧ p₃.Prime ∧ zN x ≤ p₃ := by
  fin_cases j
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, mem_switchedTriples_zero]
    unfold pairOK
    rw [ite_eq_left rfl]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -⟩
      exact ⟨h4, ⟨h1, h2, h8, h5, h6, h7⟩, h3, h9⟩
    · rintro ⟨h4, ⟨h1, h2, h8, h5, h6, h7⟩, h3, h9⟩
      have hp1 := h1.pos
      have hp2 := h2.pos
      have hp3 := h3.pos
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_⟩
      · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
      · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
      · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, mem_switchedTriples_one]
    unfold pairOK
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩
      exact ⟨h4, ⟨h1, h2, h7, h5, h6⟩, h3, h8⟩
    · rintro ⟨h4, ⟨h1, h2, h7, h5, h6⟩, h3, h8⟩
      have hp1 := h1.pos
      have hp2 := h2.pos
      have hp3 := h3.pos
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_⟩
      · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
      · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
      · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)

/-- **The factorisation** `a_j(x, m) = (α_j ∗ β)(m)` for `m ⩾ 1`: a triple
`(p₁, p₂, p₃)` is a pair `(p₁, p₂)` with product `k ∣ m` together with the prime
`p₃ = m/k ⩾ z`. -/
theorem switchedA_eq_conv (j : Fin 2) (x m : ℕ) (hm : 1 ≤ m) :
    (switchedA j x m : ℂ) = dirichletConvC (switchedAlpha j x) (switchedBeta x) m := by
  unfold switchedA dirichletConvC
  have hmaps : ((switchedTriples j x m : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)).MapsTo
      (fun t => t.1 * t.2.1) (m.divisors : Set ℕ) := by
    rintro ⟨p₁, p₂, p₃⟩ ht
    have ht' := mem_switchedTriples_iff_pair.mp (mem_coe.mp ht)
    rw [mem_coe, Nat.mem_divisors]
    exact ⟨⟨p₃, ht'.1.symm⟩, by omega⟩
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
  have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
  unfold switchedAlpha switchedBeta
  by_cases hβ : (m / k).Prime ∧ zN x ≤ m / k
  · rw [ite_eq_left hβ, mul_one]
    congr 1
    apply card_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, p.2, m / k))
    · rintro ⟨p₁, p₂, p₃⟩ ht
      rw [mem_coe, mem_filter] at ht
      obtain ⟨ht, hkk⟩ := ht
      have ht' := mem_switchedTriples_iff_pair.mp ht
      rw [mem_coe, mem_switchedPairs]
      exact ⟨hkk, ht'.2.1⟩
    · rintro ⟨p₁, p₂⟩ hp
      rw [mem_coe, mem_switchedPairs] at hp
      rw [mem_coe, mem_filter, mem_switchedTriples_iff_pair]
      refine ⟨⟨?_, hp.2, hβ.1, hβ.2⟩, hp.1⟩
      rw [hp.1]
      exact Nat.mul_div_cancel' hkm
    · rintro ⟨p₁, p₂, p₃⟩ ht
      rw [mem_coe, mem_filter] at ht
      obtain ⟨ht, hkk⟩ := ht
      have ht' := mem_switchedTriples_iff_pair.mp ht
      simp only at hkk ⊢
      have h3 : p₃ = m / k := by
        rw [← ht'.1, ← hkk, Nat.mul_div_cancel_left _ (hkk ▸ hk0)]
      rw [h3]
    · rintro ⟨p₁, p₂⟩ _
      rfl
  · rw [ite_eq_right hβ, mul_zero, Nat.cast_eq_zero, card_eq_zero]
    apply filter_eq_empty_iff.mpr
    rintro ⟨p₁, p₂, p₃⟩ ht hkk
    have ht' := mem_switchedTriples_iff_pair.mp ht
    simp only at hkk
    have h3 : p₃ = m / k := by
      rw [← ht'.1, ← hkk, Nat.mul_div_cancel_left _ (hkk ▸ hk0)]
    exact hβ ⟨h3 ▸ ht'.2.2.1, h3 ▸ ht'.2.2.2⟩

/-- Two ordered factorisations `p₁p₂ = q₁q₂` into primes, `p₁ ⩽ p₂`, `q₁ ⩽ q₂`,
coincide. -/
theorem ordered_prime_pair_unique {p₁ p₂ q₁ q₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    (h : p₁ * p₂ = q₁ * q₂) : p₁ = q₁ ∧ p₂ = q₂ := by
  have hp1 : p₁ = q₁ ∨ p₁ = q₂ := by
    have hd : p₁ ∣ q₁ * q₂ := ⟨p₂, h.symm⟩
    rcases (Nat.Prime.dvd_mul hp₁).mp hd with hd | hd
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp₁ hq₁).mp hd)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp hd)
  have hq1 : q₁ = p₁ ∨ q₁ = p₂ := by
    have hd : q₁ ∣ p₁ * p₂ := ⟨q₂, h⟩
    rcases (Nat.Prime.dvd_mul hq₁).mp hd with hd | hd
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq₁ hp₁).mp hd)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq₁ hp₂).mp hd)
  have h11 : p₁ = q₁ := by
    rcases hp1 with h1 | h1
    · exact h1
    rcases hq1 with h2 | h2
    · exact h2.symm
    omega
  refine ⟨h11, ?_⟩
  rw [h11] at h
  exact Nat.eq_of_mul_eq_mul_left hq₁.pos h

/-- `|α_j(k)| ⩽ 1`: the smaller prime of an ordered pair is determined by `k`. -/
theorem norm_switchedAlpha_le (j : Fin 2) (x k : ℕ) (hx : 1 ≤ x) : ‖switchedAlpha j x k‖ ≤ 1 := by
  unfold switchedAlpha
  rw [Complex.norm_natCast]
  have h : (switchedPairs j x k).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq
    rw [mem_switchedPairs] at hp hq
    have hpb := pairOK_bounds hx hp.2
    have hqb := pairOK_bounds hx hq.2
    have hu := ordered_prime_pair_unique hp.2.1 hp.2.2.1 hq.2.1 hq.2.2.1 hpb.1 hqb.1
      (hp.1.trans hq.1.symm)
    rw [hu.1, hu.2]
  exact_mod_cast h

theorem norm_switchedBeta_le (x n : ℕ) : ‖switchedBeta x n‖ ≤ 1 := by
  unfold switchedBeta
  split_ifs
  · rw [norm_one]
  · rw [norm_zero]; exact zero_le_one

theorem switchedBeta_zero (x : ℕ) : switchedBeta x 0 = 0 := by
  unfold switchedBeta
  rw [ite_eq_right (fun h => Nat.not_prime_zero h.1)]

/-- The admissible pairs of a nonzero `α_j(k)`. -/
theorem exists_pair_of_switchedAlpha_ne_zero {j : Fin 2} {x k : ℕ}
    (h : switchedAlpha j x k ≠ 0) :
    ∃ p₁ p₂, p₁ * p₂ = k ∧ pairOK j x p₁ p₂ := by
  unfold switchedAlpha at h
  rw [Nat.cast_ne_zero, ← pos_iff_ne_zero, card_pos] at h
  obtain ⟨⟨p₁, p₂⟩, hp⟩ := h
  exact ⟨p₁, p₂, (mem_switchedPairs.mp hp)⟩

/-- `x^{2/5} ⩽ z·y`: `1/10 + 997/3000 = 1297/3000 ⩾ 2/5`. -/
theorem rpow_two_fifths_le_zN_mul_yN {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (zN x : ℝ) * (yN x : ℝ) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hz : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ zN x := Nat.le_ceil _
  have hy : (x : ℝ) ^ ((997 : ℝ) / 3000) ≤ yN x := Nat.le_ceil _
  have hsum : (x : ℝ) ^ ((1 : ℝ) / 10) * (x : ℝ) ^ ((997 : ℝ) / 3000) =
      (x : ℝ) ^ ((1297 : ℝ) / 3000) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hmono : (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (x : ℝ) ^ ((1297 : ℝ) / 3000) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (x : ℝ) ^ ((1297 : ℝ) / 3000) := hmono
    _ = (x : ℝ) ^ ((1 : ℝ) / 10) * (x : ℝ) ^ ((997 : ℝ) / 3000) := hsum.symm
    _ ≤ (zN x : ℝ) * (yN x : ℝ) :=
        mul_le_mul hz hy (by positivity) (Nat.cast_nonneg _)

/-- `(7x^{2/3})³ = 343x²`. -/
theorem seven_rpow_two_thirds_cube (x : ℕ) :
    (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 343 * (x : ℝ) ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ ((2 : ℝ) / 3)), ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- **The support of `α_j`**: `2 ⩽ k`, `x^{2/5} ⩽ k ⩽ 7x^{2/3}`. The upper bound is
`k³ = (p₁p₂)³ ⩽ (p₁p₂²)² ⩽ (4x + 3)² ⩽ 49x²`, from `p₁ ⩽ p₂`. -/
theorem switchedAlpha_support {j : Fin 2} {x k : ℕ} (hx : 1 ≤ x)
    (h : switchedAlpha j x k ≠ 0) :
    2 ≤ k ∧ (x : ℝ) ^ ((2 : ℝ) / 5) ≤ k ∧ (k : ℝ) ≤ 7 * (x : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨p₁, p₂, hk, hok⟩ := exists_pair_of_switchedAlpha_ne_zero h
  have hb := pairOK_bounds hx hok
  have hp₁ := hok.1
  have hp₂ := hok.2.1
  have hN := hok.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hk]
    exact le_trans hp₁.two_le (Nat.le_mul_of_pos_right _ hp₂.pos)
  · rw [← hk, Nat.cast_mul]
    exact (rpow_two_fifths_le_zN_mul_yN hx).trans
      (mul_le_mul (by exact_mod_cast hb.2.1) (by exact_mod_cast hb.2.2) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))
  · -- `k³ ⩽ 49x² ⩽ (7x^{2/3})³`
    have hcube : k ^ 3 ≤ (NS x) ^ 2 := by
      rw [← hk]
      have h1 : (p₁ * p₂) ^ 3 ≤ (p₁ * p₂ ^ 2) ^ 2 := by
        have : (p₁ * p₂) ^ 3 = p₁ ^ 2 * p₂ ^ 3 * p₁ := by ring
        have h2 : (p₁ * p₂ ^ 2) ^ 2 = p₁ ^ 2 * p₂ ^ 3 * p₂ := by ring
        rw [this, h2]
        exact Nat.mul_le_mul_left _ hb.1
      exact h1.trans (Nat.pow_le_pow_left hN 2)
    have hcube' : (k : ℝ) ^ 3 ≤ 343 * (x : ℝ) ^ 2 := by
      have h1 : ((k ^ 3 : ℕ) : ℝ) ≤ ((NS x ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcube
      push_cast [NS] at h1
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      nlinarith
    rw [← seven_rpow_two_thirds_cube x] at hcube'
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp hcube'

/-- **Even values carry no weight** once `z ⩾ 3`: every factor of a triple is a prime
`⩾ z`, hence odd. -/
theorem switchedA_eq_zero_of_even {j : Fin 2} {x m : ℕ} (hx : 1 ≤ x) (hz : 3 ≤ zN x)
    (hm : Even m) : switchedA j x m = 0 := by
  unfold switchedA
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨p₁, p₂, p₃⟩ ht
  have ht' := mem_switchedTriples_iff_pair.mp ht
  have hb := pairOK_bounds hx ht'.2.1
  have hodd : ∀ p, p.Prime → zN x ≤ p → Odd p := fun p hp hzp =>
    hp.odd_of_ne_two (by omega)
  have h1 := hodd p₁ ht'.2.1.1 hb.2.1
  have h2 := hodd p₂ ht'.2.1.2.1 (hb.2.1.trans hb.1)
  have h3 := hodd p₃ ht'.2.2.1 ht'.2.2.2
  have hodd' : Odd m := by rw [← ht'.1]; exact (h1.mul h2).mul h3
  exact (Nat.not_even_iff_odd.mpr hodd') hm

/-! ### WS3: the remainder sum as a sum of discrepancies -/

/-- The switched window convolution `c = 1_{[2x+3, 4x+2]}·(α_j ∗ β)`. -/
noncomputable def switchedConv (j : Fin 2) (x : ℕ) : ℕ → ℂ :=
  windowConv (switchedAlpha j x) (switchedBeta x) (2 * x + 3) (4 * x + 2)

/-- A filtered sum of the window convolution over `[1, Y]` is the sum of `α ∗ β` over
the window. -/
theorem sum_filter_windowConv (α β : ℕ → ℂ) (Y₁ Y : ℕ) (hY₁ : 1 ≤ Y₁) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ n ∈ (Icc 1 Y).filter P, windowConv α β Y₁ Y n =
      ∑ n ∈ (Ico Y₁ (Y + 1)).filter P, dirichletConvC α β n := by
  have hsub : (Ico Y₁ (Y + 1)).filter P ⊆ (Icc 1 Y).filter P := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    rw [mem_Ico] at hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hn, _⟩ := mem_filter.mp hn
    rw [mem_Ico] at hn
    unfold windowConv
    rw [ite_eq_left ⟨hn.1, by omega⟩]
  · intro n hn hn'
    obtain ⟨hn1, hp⟩ := mem_filter.mp hn
    unfold windowConv
    apply ite_eq_right
    intro hw
    exact hn' (mem_filter.mpr ⟨mem_Ico.mpr ⟨hw.1, by omega⟩, hp⟩)

/-- On the window the convolution is `a_j`. -/
theorem sum_filter_switchedConv (j : Fin 2) (x : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Icc 1 (4 * x + 2)).filter P, switchedConv j x n =
      ((∑ m ∈ (switchedValues x).filter P, switchedA j x m : ℕ) : ℂ) := by
  unfold switchedConv
  rw [sum_filter_windowConv _ _ _ _ (by omega), Nat.cast_sum]
  have hw : Ico (2 * x + 3) (4 * x + 2 + 1) = switchedValues x := rfl
  rw [hw]
  apply sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := by
    have := (mem_Ico.mp (mem_filter.mp hm).1).1
    omega
  rw [switchedA_eq_conv j x m hm1]

/-- Coprimality to `2r` and to `r` agree on the weighted values (all odd once `z ⩾ 3`). -/
theorem switchedWCoprime_eq_two_mul (j : Fin 2) (x r : ℕ) (hx : 1 ≤ x) (hz : 3 ≤ zN x) :
    ∑ m ∈ (switchedValues x).filter (fun m => Nat.Coprime m (2 * r)), switchedA j x m =
      switchedWCoprime j x r := by
  unfold switchedWCoprime
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases ha : switchedA j x m = 0
  · rw [ha]
    simp only [ite_self]
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with he | ho
    · exact absurd (switchedA_eq_zero_of_even hx hz he) ha
    · exact ho
  have hiff : Nat.Coprime m (2 * r) ↔ Nat.Coprime m r := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Nat.coprime_two_right.mpr hodd, h⟩
  by_cases hc : Nat.Coprime m r
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

/-- **One modulus**: the switched remainder at `r` is the discrepancy of the window
convolution at `q = 2r`, class `1`. -/
theorem switched_term_eq (j : Fin 2) (x r : ℕ) (hx : 1 ≤ x) (hz : 3 ≤ zN x) :
    |(switchedClass j x r : ℝ) - (switchedWCoprime j x r : ℝ) / (Nat.totient (2 * r) : ℝ)| =
      ‖apDiscrepancy (switchedConv j x) (4 * x + 2) (2 * r) 1‖ := by
  unfold apDiscrepancy
  rw [sum_filter_switchedConv, sum_filter_switchedConv, switchedWCoprime_eq_two_mul j x r hx hz]
  have hcl : ∑ m ∈ (switchedValues x).filter (fun m => Nat.ModEq (2 * r) m 1), switchedA j x m =
      switchedClass j x r := rfl
  rw [hcl]
  have hc : ((switchedClass j x r : ℕ) : ℂ) -
      ((Nat.totient (2 * r) : ℕ) : ℂ)⁻¹ * ((switchedWCoprime j x r : ℕ) : ℂ) =
        (((switchedClass j x r : ℝ) -
          (switchedWCoprime j x r : ℝ) / (Nat.totient (2 * r) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]

/-- **The expansion**: for `x ⩾ 1` and `z ⩾ 3`, the switched remainder sum is at most
`Σ_{q ⩽ 2⌊D⌋} |Δ(c; 4x + 2, q, 1)|`. -/
theorem switchedRemSum_le (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (hz : 3 ≤ zN x) :
    switchedRemSum j x ≤ ∑ q ∈ Icc 1 (2 * ⌊switchedLevel x⌋₊),
      ‖apDiscrepancy (switchedConv j x) (4 * x + 2) q 1‖ := by
  unfold switchedRemSum
  rw [sum_congr rfl (fun r _ => switched_term_eq j x r hx hz)]
  set S := (Icc 1 ⌊switchedLevel x⌋₊).filter Squarefree with hS
  have himg : ∑ r ∈ S, ‖apDiscrepancy (switchedConv j x) (4 * x + 2) (2 * r) 1‖ =
      ∑ q ∈ S.image (fun r => 2 * r), ‖apDiscrepancy (switchedConv j x) (4 * x + 2) q 1‖ := by
    rw [sum_image]
    intro a _ b _ hab
    simp only at hab
    omega
  rw [himg]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    have hr' := mem_Icc.mp (mem_filter.mp hr).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro q _ _
    exact norm_nonneg _

/-! ### WS3: the small-conductor input for `β` -/

/-- The prime sum `Σ_{p ⩽ T, (p, l) = 1} ξ(p)`. -/
noncomputable def primeSumCoprime {d : ℕ} (ξ : DirichletCharacter ℂ d) (l T : ℕ) : ℂ :=
  ∑ p ∈ (range (T + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p l), ξ (p : ZMod d)

/-- The inner window sum of `β` is a prime sum over `(a, b]` with
`a = max(⌊(Y₁ − 1)/k⌋, z − 1)` and `b = ⌊Y/k⌋`. -/
theorem betaWindowSum_switchedBeta_eq (x : ℕ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y k l : ℕ) (hk : 1 ≤ k) (hY₁ : 1 ≤ Y₁) (hz : 1 ≤ zN x) :
    betaWindowSum (switchedBeta x) ξ Y₁ Y k l =
      ∑ n ∈ (range (Y / k + 1)).filter
        (fun n => max ((Y₁ - 1) / k) (zN x - 1) < n ∧ (n.Prime ∧ Nat.Coprime n l)),
        ξ (n : ZMod d) := by
  unfold betaWindowSum switchedBeta
  have hstep : ∀ n ∈ (range (Y + 1)).filter (fun n => Y₁ ≤ k * n ∧ k * n ≤ Y ∧ Nat.Coprime n l),
      (if n.Prime ∧ zN x ≤ n then (1 : ℂ) else 0) * ξ (n : ZMod d) =
        if n.Prime ∧ zN x ≤ n then ξ (n : ZMod d) else 0 := by
    intro n _
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl hstep, ← sum_filter, filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, mem_range]
  have hk0 : 0 < k := hk
  have h1 : Y₁ ≤ k * n ↔ (Y₁ - 1) / k < n := by
    rw [Nat.div_lt_iff_lt_mul hk0, mul_comm]
    generalize n * k = t
    omega
  have h2 : k * n ≤ Y ↔ n ≤ Y / k := by
    rw [Nat.le_div_iff_mul_le hk0, mul_comm]
  have h3 : n ≤ Y / k → n < Y + 1 := fun h => by
    have := Nat.div_le_self Y k
    omega
  rw [h1, h2]
  constructor
  · rintro ⟨_, ⟨ha, hb, hc⟩, hp, hzn⟩
    exact ⟨by omega, max_lt ha (by omega), hp, hc⟩
  · rintro ⟨hb, hmax, hp, hc⟩
    obtain ⟨ha, hzn⟩ := max_lt_iff.mp hmax
    exact ⟨h3 (by omega), ⟨ha, by omega, hc⟩, hp, by omega⟩

/-- A filtered sum over `(a, b]` as a difference of two sums from `0`. -/
theorem sum_Ioc_filter_eq_sub (f : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] (a b : ℕ)
    (hab : a ≤ b) :
    ∑ n ∈ (range (b + 1)).filter (fun n => a < n ∧ P n), f n =
      ∑ n ∈ (range (b + 1)).filter P, f n - ∑ n ∈ (range (a + 1)).filter P, f n := by
  have hsub : (range (a + 1)).filter P ⊆ (range (b + 1)).filter P := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    rw [mem_range] at hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, mem_range, mem_sdiff, not_and]
  constructor
  · rintro ⟨hb, ha, hp⟩
    exact ⟨⟨hb, hp⟩, fun h => absurd h (by omega)⟩
  · rintro ⟨⟨hb, hp⟩, hn⟩
    by_cases h : n < a + 1
    · exact absurd hp (hn h)
    · exact ⟨hb, by omega, hp⟩

/-- **The window bound from a prime-sum bound**: if `|Σ_{p ⩽ T, (p,l)=1} ξ(p)| ⩽ MT + ν'`
for every `T ⩾ T_min`, with `T_min ⩽ z − 1`, then the inner window sum of `β` at `k` is at
most `2M·Y/k + 2ν'`. -/
theorem norm_betaWindowSum_switchedBeta_le (x : ℕ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y k l : ℕ) (hk : 1 ≤ k) (hY₁ : 1 ≤ Y₁) (hz : 1 ≤ zN x) (Tmin : ℕ)
    (hTmin : Tmin ≤ zN x - 1) (M ν' : ℝ) (hM : 0 ≤ M) (hν' : 0 ≤ ν')
    (hS : ∀ T, Tmin ≤ T → ‖primeSumCoprime ξ l T‖ ≤ M * T + ν') :
    ‖betaWindowSum (switchedBeta x) ξ Y₁ Y k l‖ ≤ 2 * M * ((Y : ℝ) / k) + 2 * ν' := by
  rw [betaWindowSum_switchedBeta_eq x ξ Y₁ Y k l hk hY₁ hz]
  set a := max ((Y₁ - 1) / k) (zN x - 1) with ha
  set b := Y / k with hb
  have hbY : (b : ℝ) ≤ (Y : ℝ) / k := Nat.cast_div_le
  have hRHS : 0 ≤ 2 * M * ((Y : ℝ) / k) + 2 * ν' := by positivity
  by_cases hab : a ≤ b
  · rw [sum_Ioc_filter_eq_sub _ _ a b hab]
    have hTa : Tmin ≤ a := hTmin.trans (le_max_right _ _)
    have hSb := hS b (hTa.trans hab)
    have hSa := hS a hTa
    unfold primeSumCoprime at hSb hSa
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    refine (norm_sub_le _ _).trans ?_
    have h1 : M * (b : ℝ) ≤ M * ((Y : ℝ) / k) := mul_le_mul_of_nonneg_left hbY hM
    have h2 : M * (a : ℝ) ≤ M * ((Y : ℝ) / k) := mul_le_mul_of_nonneg_left (hab'.trans hbY) hM
    linarith
  · have hempty : (range (b + 1)).filter (fun n => a < n ∧ (n.Prime ∧ Nat.Coprime n l)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn h
      rw [mem_range] at hn
      omega
    rw [hempty, sum_empty, norm_zero]
    exact hRHS

/-- **The coprime prime sum from Siegel–Walfisz**: with the WS2 bound `hW`, for
`T ⩾ T_min ⩾ T₀` and `d ⩽ (log T_min)^B`,
`|Σ_{p ⩽ T, (p,l)=1} ξ(p)| ⩽ d·C·exp(−c√(log T_min))·T + 2 log l`. -/
theorem norm_primeSumCoprime_le (B C c : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C) (T₀ : ℕ)
    (hW : ∀ T : ℕ, T₀ ≤ T → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log T ^ B →
      ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
        ‖∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
          d * (C * T * Real.exp (-c * Real.sqrt (Real.log T))))
    (Tmin : ℕ) (hT0 : T₀ ≤ Tmin) (hT1 : 1 ≤ Tmin) {d : ℕ} (hd1 : 1 ≤ d)
    (hdB : (d : ℝ) ≤ Real.log Tmin ^ B) (ξ : DirichletCharacter ℂ d) (hξ : ξ ≠ 1)
    (l : ℕ) (hl : 1 ≤ l) (T : ℕ) (hT : Tmin ≤ T) :
    ‖primeSumCoprime ξ l T‖ ≤
      (d * C * Real.exp (-c * Real.sqrt (Real.log Tmin))) * T + 2 * Real.log l := by
  have hTmin0 : (0 : ℝ) < Tmin := by exact_mod_cast hT1
  have hTT : (Tmin : ℝ) ≤ T := by exact_mod_cast hT
  have hlogle : Real.log Tmin ≤ Real.log T := Real.log_le_log hTmin0 hTT
  have hlog0 : 0 ≤ Real.log Tmin := Real.log_nonneg (by exact_mod_cast hT1)
  have hdT : (d : ℝ) ≤ Real.log T ^ B :=
    hdB.trans (Real.rpow_le_rpow hlog0 hlogle hB)
  have hfull := hW T (hT0.trans hT) d hd1 hdT ξ hξ
  have hω := norm_primeCharSum_coprime_sub_le T d l hl ξ
  have hω2 := cardDistinctFactors_le_two_log l hl
  have hexp : Real.exp (-c * Real.sqrt (Real.log T)) ≤
      Real.exp (-c * Real.sqrt (Real.log Tmin)) := by
    apply Real.exp_le_exp.mpr
    have := Real.sqrt_le_sqrt hlogle
    nlinarith
  have hfull' : ‖∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
      (d * C * Real.exp (-c * Real.sqrt (Real.log Tmin))) * T := by
    refine hfull.trans ?_
    have hdC : 0 ≤ (d : ℝ) * C * T := by positivity
    calc (d : ℝ) * (C * T * Real.exp (-c * Real.sqrt (Real.log T)))
        = (d * C * T) * Real.exp (-c * Real.sqrt (Real.log T)) := by ring
      _ ≤ (d * C * T) * Real.exp (-c * Real.sqrt (Real.log Tmin)) :=
          mul_le_mul_of_nonneg_left hexp hdC
      _ = (d * C * Real.exp (-c * Real.sqrt (Real.log Tmin))) * T := by ring
  unfold primeSumCoprime
  have htri := norm_add_le
    (∑ p ∈ (range (T + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p l), ξ (p : ZMod d) -
      ∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d))
    (∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d))
  rw [sub_add_cancel] at htri
  linarith

/-! ### WS3: eventual inequalities -/

/-- `(log x)^m·x^θ ⩽ εx` eventually, for `θ < 1`. -/
theorem eventually_log_pow_mul_rpow_le (m : ℕ) {θ : ℝ} (hθ : θ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ m * (x : ℝ) ^ θ ≤ ε * x := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by linarith : (0 : ℝ) < 1 - θ)).bound hε
  have h2 : ∀ᶠ X : ℝ in Filter.atTop, Real.log X ^ m * X ^ θ ≤ ε * X := by
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with X hX hX1
    have hX0 : 0 < X := by linarith
    have hl : 0 ≤ Real.log X := Real.log_nonneg hX1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _),
      Real.rpow_natCast] at hX
    calc Real.log X ^ m * X ^ θ ≤ ε * X ^ (1 - θ) * X ^ θ :=
          mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hX0.le _)
      _ = ε * X := by rw [mul_assoc, ← Real.rpow_add hX0, sub_add_cancel, Real.rpow_one]
  exact tendsto_natCast_atTop_atTop.eventually h2

/-- `log x ⩾ M` eventually. -/
theorem eventually_log_ge (M : ℝ) : ∀ᶠ x : ℕ in Filter.atTop, M ≤ Real.log x :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

/-- `x^θ ⩾ M` eventually, for `θ > 0`. -/
theorem eventually_rpow_ge {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    ∀ᶠ x : ℕ in Filter.atTop, M ≤ (x : ℝ) ^ θ :=
  ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

/-- `(log x)^m·exp(−a√(log x)) ⩽ ε` eventually (from `rpow_mul_exp_le`, Brief 67). -/
theorem eventually_log_pow_mul_exp_le (m : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in Filter.atTop,
      Real.log x ^ m * Real.exp (-(a * Real.sqrt (Real.log x))) ≤ ε := by
  set K := 1 / ((2 * a) ^ 2) ^ ((m : ℝ) + 1) with hK
  filter_upwards [eventually_log_ge 1, eventually_log_ge ((8 * ((m : ℝ) + 1)) ^ 4 / (2 * a) ^ 2),
    eventually_log_ge (K / ε)] with x h1 h2 h3
  set ℓ := Real.log x with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have ha2 : 0 < (2 * a) ^ 2 := by positivity
  have h2' : (8 * ((m : ℝ) + 1)) ^ 4 ≤ (2 * a) ^ 2 * ℓ := by
    rw [div_le_iff₀ ha2] at h2
    linarith
  have hmain := MoebiusProgressions.rpow_mul_exp_le ℓ m (2 * a) (Nat.cast_nonneg m)
    (by positivity) hℓ0 h2'
  rw [Real.rpow_natCast, show 2 * a / 2 * Real.sqrt ℓ = a * Real.sqrt ℓ by ring] at hmain
  have hKε : K ≤ ε * ℓ := by
    rw [div_le_iff₀ hε] at h3
    linarith
  have hP : ℓ * (ℓ ^ m * Real.exp (-(a * Real.sqrt ℓ))) ≤ ℓ * ε := by
    rw [← mul_assoc]
    linarith
  exact le_of_mul_le_mul_left hP hℓ0

/-- `(ℓ/25)^{k+1} ⩾ ℓ^k` once `ℓ ⩾ 25^{k+1}`. -/
theorem pow_le_div_pow_succ (ℓ : ℝ) (k : ℕ) (hℓ : (25 : ℝ) ^ (k + 1) ≤ ℓ) :
    ℓ ^ k ≤ (ℓ / 25) ^ (k + 1) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have h25 : (0 : ℝ) < 25 ^ (k + 1) := by positivity
  rw [div_pow, le_div_iff₀ h25, pow_succ]
  exact mul_le_mul_of_nonneg_left hℓ (pow_nonneg hℓ0 k)

/-- With `t = x^{1/50} ⩾ 2`: `z ⩾ 3`, `z − 1 ⩾ t²` and `log(z − 1) ⩾ (log x)/25`. -/
theorem zN_facts (x : ℕ) (ht : 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 50)) :
    3 ≤ zN x ∧ ((x : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 ≤ ((zN x - 1 : ℕ) : ℝ) ∧
      Real.log x / 25 ≤ Real.log ((zN x - 1 : ℕ) : ℝ) := by
  set t := (x : ℝ) ^ ((1 : ℝ) / 50) with htdef
  have hx0 : (0 : ℝ) < x := by
    by_contra h
    have hx : (x : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [htdef, hx, Real.zero_rpow (by norm_num)] at ht
    linarith
  have h5 : t ^ 5 = (x : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hz : t ^ 5 ≤ (zN x : ℝ) := h5 ▸ Nat.le_ceil _
  have ht3 : 8 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have ht5 : t ^ 2 + 2 ≤ t ^ 5 := by
    have : t ^ 5 = t ^ 2 * t ^ 3 := by ring
    rw [this]
    nlinarith
  have hz3 : (3 : ℝ) ≤ zN x := by nlinarith [sq_nonneg t]
  have hz3' : 3 ≤ zN x := by exact_mod_cast hz3
  have hcast : ((zN x - 1 : ℕ) : ℝ) = (zN x : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : t ^ 2 ≤ ((zN x - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  refine ⟨hz3', hsq, ?_⟩
  have ht0 : 0 < t ^ 2 := by positivity
  have hlog := Real.log_le_log ht0 hsq
  have hlt : Real.log (t ^ 2) = Real.log x / 25 := by
    rw [Real.log_pow, htdef, Real.log_rpow hx0]
    push_cast
    ring
  linarith

/-! ### WS3: the instance bounds -/

theorem log_four_mul_add_two_le {x : ℕ} (hx : 5 ≤ x) :
    Real.log ((4 * x + 2 : ℕ) : ℝ) ≤ 2 * Real.log x := by
  have hx5 : (5 : ℝ) ≤ x := by exact_mod_cast hx
  have h : ((4 * x + 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
    push_cast
    nlinarith
  calc Real.log ((4 * x + 2 : ℕ) : ℝ) ≤ Real.log ((x : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) h
    _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring

/-- The modulus range `Q = 2⌊x^{499/1000}⌋`. -/
noncomputable def switchedQ (x : ℕ) : ℕ := 2 * ⌊switchedLevel x⌋₊

theorem one_le_switchedLevel {x : ℕ} (hx : 1 ≤ x) : 1 ≤ switchedLevel x :=
  Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem switchedLevel_le_self {x : ℕ} (hx : 1 ≤ x) : switchedLevel x ≤ x := by
  unfold switchedLevel
  calc (x : ℝ) ^ ((499 : ℝ) / 1000) ≤ (x : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)
    _ = x := Real.rpow_one _

theorem two_le_switchedQ {x : ℕ} (hx : 1 ≤ x) : 2 ≤ switchedQ x := by
  unfold switchedQ
  have : 1 ≤ ⌊switchedLevel x⌋₊ := Nat.le_floor (by exact_mod_cast one_le_switchedLevel hx)
  omega

theorem switchedQ_le {x : ℕ} (hx : 1 ≤ x) : switchedQ x ≤ 2 * x := by
  unfold switchedQ
  have : ⌊switchedLevel x⌋₊ ≤ x := by
    have h := (Nat.floor_le (by linarith [one_le_switchedLevel hx])).trans (switchedLevel_le_self hx)
    exact_mod_cast h
  omega

theorem log_switchedQ_le {x : ℕ} (hx : 2 ≤ x) :
    0 ≤ Real.log (switchedQ x) ∧ Real.log (switchedQ x) ≤ 2 * Real.log x := by
  have hQ2 := two_le_switchedQ (by omega : 1 ≤ x)
  have hQx := switchedQ_le (by omega : 1 ≤ x)
  have hQ0 : (0 : ℝ) < switchedQ x := by exact_mod_cast (by omega : 0 < switchedQ x)
  refine ⟨Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ switchedQ x)), ?_⟩
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h : (switchedQ x : ℝ) ≤ (x : ℝ) ^ 2 := by
    have : (switchedQ x : ℝ) ≤ 2 * x := by exact_mod_cast hQx
    nlinarith
  calc Real.log (switchedQ x) ≤ Real.log ((x : ℝ) ^ 2) := Real.log_le_log hQ0 h
    _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring

/-- `x^a ⩽ x^{999/1000}` for `a ⩽ 999/1000`. -/
theorem rpow_le_rpow_theta {x : ℕ} (hx : 1 ≤ x) {a : ℝ} (ha : a ≤ 999 / 1000) :
    (x : ℝ) ^ a ≤ (x : ℝ) ^ ((999 : ℝ) / 1000) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)

theorem K₁_facts {x : ℕ} (hx : 7 ≤ x) :
    1 ≤ 7 * (x : ℝ) ^ ((2 : ℝ) / 3) ∧
      7 * (x : ℝ) ^ ((2 : ℝ) / 3) ≤ 7 * (x : ℝ) ^ ((999 : ℝ) / 1000) ∧
      Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) ≤ 2 * Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hx7 : (7 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (1 : ℝ) ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hx1 (by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · have := rpow_le_rpow_theta (by omega : 1 ≤ x) (a := (2 : ℝ) / 3) (by norm_num)
    linarith
  · have hle : (x : ℝ) ^ ((2 : ℝ) / 3) ≤ x := by
      calc (x : ℝ) ^ ((2 : ℝ) / 3) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one _
    have h : 7 * (x : ℝ) ^ ((2 : ℝ) / 3) ≤ (x : ℝ) ^ 2 := by nlinarith
    calc Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) ≤ Real.log ((x : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) h
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring

/-- `√(K₁Y) ⩽ 7x^{999/1000}` with `K₁ = 7x^{2/3}`, `Y = 4x + 2`. -/
theorem sqrt_K₁_mul_Y_le {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)) ≤
      7 * (x : ℝ) ^ ((999 : ℝ) / 1000) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hY : ((4 * x + 2 : ℕ) : ℝ) ≤ 6 * x := by push_cast; linarith
  have h56 : ((x : ℝ) ^ ((5 : ℝ) / 6)) ^ 2 = (x : ℝ) ^ ((2 : ℝ) / 3) * x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    have h := Real.rpow_add hx0 ((2 : ℝ) / 3) 1
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hprod : 7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ) ≤
      (7 * (x : ℝ) ^ ((5 : ℝ) / 6)) ^ 2 := by
    rw [mul_pow, h56]
    have h0 : 0 ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have h1 := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (by positivity)] at h1
  have h2 := rpow_le_rpow_theta hx (a := (5 : ℝ) / 6) (by norm_num)
  linarith

/-- `2Y/√K₀ ⩽ 12x^{999/1000}` with `K₀ = x^{2/5}`. -/
theorem two_Y_div_sqrt_K₀_le {x : ℕ} (hx : 1 ≤ x) :
    2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5)) ≤
      12 * (x : ℝ) ^ ((999 : ℝ) / 1000) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hs : Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5)) = (x : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    norm_num
  have h45 : (x : ℝ) ^ ((4 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 5) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hpos : 0 < (x : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hx0 _
  rw [hs, div_le_iff₀ hpos]
  have hY : ((4 * x + 2 : ℕ) : ℝ) ≤ 6 * x := by push_cast; linarith
  have h2 := rpow_le_rpow_theta hx (a := (4 : ℝ) / 5) (by norm_num)
  have h3 : 12 * (x : ℝ) = 12 * ((x : ℝ) ^ ((4 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 5)) := by rw [h45]
  nlinarith

/-- `Q√Y ⩽ 6x^{999/1000}`. -/
theorem switchedQ_mul_sqrt_le {x : ℕ} (hx : 1 ≤ x) :
    (switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ) ≤ 6 * (x : ℝ) ^ ((999 : ℝ) / 1000) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hQ : (switchedQ x : ℝ) ≤ 2 * (x : ℝ) ^ ((499 : ℝ) / 1000) := by
    unfold switchedQ
    push_cast
    have := Nat.floor_le (by linarith [one_le_switchedLevel hx] : (0 : ℝ) ≤ switchedLevel x)
    unfold switchedLevel at this ⊢
    linarith
  have hsY : Real.sqrt ((4 * x + 2 : ℕ) : ℝ) ≤ 3 * (x : ℝ) ^ ((1 : ℝ) / 2) := by
    have h9 : ((4 * x + 2 : ℕ) : ℝ) ≤ (3 * (x : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hx0.le]
      norm_num
      linarith
    have := Real.sqrt_le_sqrt h9
    rwa [Real.sqrt_sq (by positivity)] at this
  have hprod : (x : ℝ) ^ ((499 : ℝ) / 1000) * (x : ℝ) ^ ((1 : ℝ) / 2) =
      (x : ℝ) ^ ((999 : ℝ) / 1000) := by
    rw [← Real.rpow_add hx0]
    norm_num
  calc (switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ)
      ≤ (2 * (x : ℝ) ^ ((499 : ℝ) / 1000)) * (3 * (x : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hQ hsY (Real.sqrt_nonneg _) (by positivity)
    _ = 6 * (x : ℝ) ^ ((999 : ℝ) / 1000) := by rw [← hprod]; ring

/-- The bracket of the general bound, group by group (pure arithmetic). -/
theorem bracket_le (L ℓ X Xθ C E lQ lY lK Y K₁ sKY YK₀ QsY : ℝ)
    (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hX : 0 ≤ X) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hlQ : lQ ≤ 2 * ℓ) (hlY0 : 0 ≤ lY) (hlY : lY ≤ 2 * ℓ)
    (hlK0 : 0 ≤ lK) (hlK : lK ≤ 2 * ℓ) (hY0 : 0 ≤ Y) (hY : Y ≤ 6 * X)
    (hK0 : 0 ≤ K₁) (hK : K₁ ≤ 7 * Xθ) (hsKY0 : 0 ≤ sKY) (hsKY : sKY ≤ 7 * Xθ)
    (hYK0 : 0 ≤ YK₀) (hYK : YK₀ ≤ 12 * Xθ) (hQsY0 : 0 ≤ QsY) (hQsY : QsY ≤ 6 * Xθ) :
    L * (2 * L * C * E * Y * (1 + lK) + 4 * lQ * K₁) +
        5400 * lY ^ 3 * (2 * Y / L + 2 * sKY + YK₀) + 7200 * lY ^ 2 * QsY ≤
      36 * C * E * X * (L ^ 2 * ℓ) + 518400 * X * (ℓ ^ 3 / L) +
        (56 * (L * ℓ) + 1123200 * ℓ ^ 3 + 172800 * ℓ ^ 2) * Xθ := by
  have hκ0 : 0 ≤ 2 * L * C * E :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL.le) hC) hE
  have h1K : 1 + lK ≤ 3 * ℓ := by linarith
  have h1 : 2 * L * C * E * Y * (1 + lK) ≤ (2 * L * C * E) * (6 * X * (3 * ℓ)) := by
    calc 2 * L * C * E * Y * (1 + lK) = (2 * L * C * E) * (Y * (1 + lK)) := by ring
      _ ≤ (2 * L * C * E) * (6 * X * (3 * ℓ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hY h1K (by linarith) (by linarith)) hκ0
  have h2 : 4 * lQ * K₁ ≤ 4 * (2 * ℓ) * (7 * Xθ) :=
    mul_le_mul (by linarith) hK hK0 (by linarith)
  have hTA : L * (2 * L * C * E * Y * (1 + lK) + 4 * lQ * K₁) ≤
      L * ((2 * L * C * E) * (6 * X * (3 * ℓ)) + 4 * (2 * ℓ) * (7 * Xθ)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL.le
  have hlY3 : lY ^ 3 ≤ (2 * ℓ) ^ 3 := pow_le_pow_left₀ hlY0 hlY 3
  have hlY2 : lY ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hlY0 hlY 2
  have hYL : 2 * Y / L ≤ 2 * (6 * X) / L := div_le_div_of_nonneg_right (by linarith) hL.le
  have hinB0 : 0 ≤ 2 * Y / L + 2 * sKY + YK₀ := by
    have : 0 ≤ 2 * Y / L := div_nonneg (by linarith) hL.le
    linarith
  have hTB : 5400 * lY ^ 3 * (2 * Y / L + 2 * sKY + YK₀) ≤
      5400 * (2 * ℓ) ^ 3 * (2 * (6 * X) / L + 2 * (7 * Xθ) + 12 * Xθ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlY3 (by norm_num)) (by linarith) hinB0
      (by positivity)
  have hTC : 7200 * lY ^ 2 * QsY ≤ 7200 * (2 * ℓ) ^ 2 * (6 * Xθ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlY2 (by norm_num)) hQsY hQsY0 (by positivity)
  have hA : L * ((2 * L * C * E) * (6 * X * (3 * ℓ)) + 4 * (2 * ℓ) * (7 * Xθ)) =
      36 * C * E * X * (L ^ 2 * ℓ) + 56 * (L * ℓ) * Xθ := by ring
  have hB : 5400 * (2 * ℓ) ^ 3 * (2 * (6 * X) / L + 2 * (7 * Xθ) + 12 * Xθ) =
      518400 * X * (ℓ ^ 3 / L) + 1123200 * ℓ ^ 3 * Xθ := by ring
  have hC' : 7200 * (2 * ℓ) ^ 2 * (6 * Xθ) = 172800 * ℓ ^ 2 * Xθ := by ring
  have hR : 36 * C * E * X * (L ^ 2 * ℓ) + 518400 * X * (ℓ ^ 3 / L) +
      (56 * (L * ℓ) + 1123200 * ℓ ^ 3 + 172800 * ℓ ^ 2) * Xθ =
      (36 * C * E * X * (L ^ 2 * ℓ) + 56 * (L * ℓ) * Xθ) +
        (518400 * X * (ℓ ^ 3 / L) + 1123200 * ℓ ^ 3 * Xθ) + 172800 * ℓ ^ 2 * Xθ := by ring
  rw [hR, ← hA, ← hB, ← hC']
  exact add_le_add (add_le_add hTA hTB) hTC

/-- The bracket is nonnegative. -/
theorem bracket_nonneg (L C E lQ lY lK Y K₁ sKY YK₀ QsY : ℝ) (hL : 0 < L)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hlQ0 : 0 ≤ lQ) (hlY0 : 0 ≤ lY) (hlK0 : 0 ≤ lK)
    (hY0 : 0 ≤ Y) (hK0 : 0 ≤ K₁) (hsKY0 : 0 ≤ sKY) (hYK0 : 0 ≤ YK₀) (hQsY0 : 0 ≤ QsY) :
    0 ≤ L * (2 * L * C * E * Y * (1 + lK) + 4 * lQ * K₁) +
        5400 * lY ^ 3 * (2 * Y / L + 2 * sKY + YK₀) + 7200 * lY ^ 2 * QsY := by
  have hκ0 : 0 ≤ 2 * L * C * E :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL.le) hC) hE
  have t1 : 0 ≤ 2 * L * C * E * Y * (1 + lK) := mul_nonneg (mul_nonneg hκ0 hY0) (by linarith)
  have t2 : 0 ≤ 4 * lQ * K₁ := mul_nonneg (mul_nonneg (by norm_num) hlQ0) hK0
  have t3 : 0 ≤ L * (2 * L * C * E * Y * (1 + lK) + 4 * lQ * K₁) :=
    mul_nonneg hL.le (add_nonneg t1 t2)
  have hinB0 : 0 ≤ 2 * Y / L + 2 * sKY + YK₀ := by
    have : 0 ≤ 2 * Y / L := div_nonneg (by linarith) hL.le
    linarith
  have t4 : 0 ≤ 5400 * lY ^ 3 * (2 * Y / L + 2 * sKY + YK₀) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlY0 3)) hinB0
  have t5 : 0 ≤ 7200 * lY ^ 2 * QsY :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlY0 2)) hQsY0
  linarith

/-- The expanded bound times `3eℓ·u`, with `L = uℓ⁵` (pure arithmetic). -/
theorem expanded_le (u ℓ X Xθ C E : ℝ) (hu1 : 1 ≤ u) (hℓ1 : 1 ≤ ℓ) (hXθ : 0 ≤ Xθ) :
    Real.exp 1 * (3 * ℓ) *
      (36 * C * E * X * ((u * ℓ ^ 5) ^ 2 * ℓ) + 518400 * X * (ℓ ^ 3 / (u * ℓ ^ 5)) +
        (56 * ((u * ℓ ^ 5) * ℓ) + 1123200 * ℓ ^ 3 + 172800 * ℓ ^ 2) * Xθ) * u ≤
      108 * Real.exp 1 * C * (u ^ 3 * ℓ ^ 12) * E * X + 1555200 * Real.exp 1 * X / ℓ +
        3888168 * Real.exp 1 * (u ^ 2 * ℓ ^ 7) * Xθ := by
  have hu0 : 0 < u := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv : ℓ * (ℓ ^ 3 / (u * ℓ ^ 5)) * u = 1 / ℓ := by
    field_simp
  have hp1 : u * ℓ ^ 4 ≤ u ^ 2 * ℓ ^ 7 := by
    have h : 1 ≤ u * ℓ ^ 3 := one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hℓ1)
    calc u * ℓ ^ 4 = (u * ℓ ^ 4) * 1 := by ring
      _ ≤ (u * ℓ ^ 4) * (u * ℓ ^ 3) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = u ^ 2 * ℓ ^ 7 := by ring
  have hp2 : u * ℓ ^ 3 ≤ u ^ 2 * ℓ ^ 7 := by
    have h : 1 ≤ u * ℓ ^ 4 := one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hℓ1)
    calc u * ℓ ^ 3 = (u * ℓ ^ 3) * 1 := by ring
      _ ≤ (u * ℓ ^ 3) * (u * ℓ ^ 4) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = u ^ 2 * ℓ ^ 7 := by ring
  have hsum : 168 * (u ^ 2 * ℓ ^ 7) + 3369600 * (u * ℓ ^ 4) + 518400 * (u * ℓ ^ 3) ≤
      3888168 * (u ^ 2 * ℓ ^ 7) := by linarith
  have hXθe : 0 ≤ Real.exp 1 * Xθ := mul_nonneg he0.le hXθ
  have heq : Real.exp 1 * (3 * ℓ) *
      (36 * C * E * X * ((u * ℓ ^ 5) ^ 2 * ℓ) + 518400 * X * (ℓ ^ 3 / (u * ℓ ^ 5)) +
        (56 * ((u * ℓ ^ 5) * ℓ) + 1123200 * ℓ ^ 3 + 172800 * ℓ ^ 2) * Xθ) * u =
      108 * Real.exp 1 * C * (u ^ 3 * ℓ ^ 12) * E * X +
        1555200 * Real.exp 1 * X * (ℓ * (ℓ ^ 3 / (u * ℓ ^ 5)) * u) +
        (Real.exp 1 * Xθ) *
          (168 * (u ^ 2 * ℓ ^ 7) + 3369600 * (u * ℓ ^ 4) + 518400 * (u * ℓ ^ 3)) := by
    ring
  rw [heq, hdiv]
  have hfin := mul_le_mul_of_nonneg_left hsum hXθe
  have e2 : 1555200 * Real.exp 1 * X * (1 / ℓ) = 1555200 * Real.exp 1 * X / ℓ := by ring
  have e3 : Real.exp 1 * Xθ * (3888168 * (u ^ 2 * ℓ ^ 7)) =
      3888168 * Real.exp 1 * (u ^ 2 * ℓ ^ 7) * Xθ := by ring
  rw [e2, ← e3]
  exact add_le_add le_rfl hfin

/-! ### WS3: the instance -/

/-- **The small-conductor hypothesis at the instance**: with the WS2 bound `hW` at
exponent `B`, `T_min = z − 1 ⩾ T₀` and `L ⩽ (log T_min)^B`, every inner window sum of `β`
is at most `κY/k + ν` with `κ = 2LC·exp(−c√(log T_min))`, `ν = 4 log Q`. -/
theorem switched_small (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (B C c : ℝ) (hB : 0 ≤ B) (hc : 0 < c)
    (hC : 0 < C) (T₀ : ℕ)
    (hW : ∀ T : ℕ, T₀ ≤ T → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log T ^ B →
      ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
        ‖∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
          d * (C * T * Real.exp (-c * Real.sqrt (Real.log T))))
    (hT0 : T₀ ≤ zN x - 1) (hT1 : 1 ≤ zN x - 1) (L : ℝ)
    (hLB : L ≤ Real.log ((zN x - 1 : ℕ) : ℝ) ^ B) (Q : ℕ) :
    ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ L → ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
      ∀ l : ℕ, 1 ≤ l → l ≤ Q → ∀ k, switchedAlpha j x k ≠ 0 →
        ‖betaWindowSum (switchedBeta x) ξ (2 * x + 3) (4 * x + 2) k l‖ ≤
          2 * L * C * Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) *
            ((4 * x + 2 : ℕ) : ℝ) / k + 4 * Real.log Q := by
  intro d hd2 hdL ξ hξ l hl1 hlQ k hk
  set E := Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hsup := switchedAlpha_support hx hk
  have hk1 : 1 ≤ k := by omega
  have hz1 : 1 ≤ zN x := by omega
  have hdB : (d : ℝ) ≤ Real.log ((zN x - 1 : ℕ) : ℝ) ^ B := hdL.trans hLB
  have hl0 : (0 : ℝ) ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl1)
  have hbound := norm_betaWindowSum_switchedBeta_le x ξ (2 * x + 3) (4 * x + 2) k l hk1
    (by omega) hz1 (zN x - 1) le_rfl (d * C * E) (2 * Real.log l) (by positivity)
    (by linarith)
    (fun T hT => norm_primeSumCoprime_le B C c hB hc hC T₀ hW (zN x - 1) hT0 hT1
      (by omega) hdB ξ hξ l hl1 T hT)
  refine hbound.trans ?_
  have hYk : 0 ≤ ((4 * x + 2 : ℕ) : ℝ) / k := by positivity
  have hd : 2 * (d * C * E) * (((4 * x + 2 : ℕ) : ℝ) / k) ≤
      2 * L * C * E * ((4 * x + 2 : ℕ) : ℝ) / k := by
    have h1 : 2 * (d * C * E) * (((4 * x + 2 : ℕ) : ℝ) / k) =
        (d : ℝ) * (2 * C * E * (((4 * x + 2 : ℕ) : ℝ) / k)) := by ring
    have h2 : 2 * L * C * E * ((4 * x + 2 : ℕ) : ℝ) / k =
        L * (2 * C * E * (((4 * x + 2 : ℕ) : ℝ) / k)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hdL (by positivity)
  have hlQ' : Real.log l ≤ Real.log Q :=
    Real.log_le_log (by exact_mod_cast hl1) (by exact_mod_cast hlQ)
  linarith

/-- The exponential piece: `108eC·ℓ^{3n+12}·E·x ⩽ x/3`. -/
theorem piece_exp_le (x n : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (ℓ : ℝ)
    (hlogT : ℓ / 25 ≤ Real.log ((zN x - 1 : ℕ) : ℝ))
    (hP1 : ℓ ^ (3 * n + 12) * Real.exp (-(c / 5 * Real.sqrt ℓ)) ≤ 1 / (324 * Real.exp 1 * C))
    (hℓ0 : 0 ≤ ℓ) :
    108 * Real.exp 1 * C * ((ℓ ^ n) ^ 3 * ℓ ^ 12) *
        Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) * x ≤ (x : ℝ) / 3 := by
  have hpow : (ℓ ^ n) ^ 3 * ℓ ^ 12 = ℓ ^ (3 * n + 12) := by ring
  have hsq : Real.sqrt ℓ / 5 ≤ Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ)) := by
    have h25 : Real.sqrt ℓ / 5 = Real.sqrt (ℓ / 25) := by
      rw [Real.sqrt_div' ℓ (by norm_num : (0 : ℝ) ≤ 25),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h25]
    exact Real.sqrt_le_sqrt hlogT
  have hEle : Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) ≤
      Real.exp (-(c / 5 * Real.sqrt ℓ)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  have hpos : 0 ≤ ℓ ^ (3 * n + 12) := by positivity
  have h1 : ℓ ^ (3 * n + 12) * Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) ≤
      1 / (324 * Real.exp 1 * C) :=
    (mul_le_mul_of_nonneg_left hEle hpos).trans hP1
  have hk : 0 ≤ 108 * Real.exp 1 * C * (x : ℝ) := by positivity
  calc 108 * Real.exp 1 * C * ((ℓ ^ n) ^ 3 * ℓ ^ 12) *
        Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) * x
      = (108 * Real.exp 1 * C * x) *
          (ℓ ^ (3 * n + 12) * Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ)))) := by
        rw [hpow]; ring
    _ ≤ (108 * Real.exp 1 * C * x) * (1 / (324 * Real.exp 1 * C)) :=
        mul_le_mul_of_nonneg_left h1 hk
    _ = (x : ℝ) / 3 := by field_simp; ring

/-- The main-term piece: `1555200e·x/ℓ ⩽ x/3` once `ℓ ⩾ 4665600e`. -/
theorem piece_main_le (x : ℕ) (ℓ : ℝ) (hℓbig : 4665600 * Real.exp 1 ≤ ℓ) :
    1555200 * Real.exp 1 * x / ℓ ≤ (x : ℝ) / 3 := by
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓbig
  rw [div_le_div_iff₀ hℓ0 (by norm_num)]
  have := mul_le_mul_of_nonneg_left hℓbig (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  linarith

/-- The power-saving piece: `3888168e·ℓ^{2n+7}·x^{999/1000} ⩽ x/3`. -/
theorem piece_power_le (x n : ℕ) (ℓ : ℝ)
    (hP3 : ℓ ^ (2 * n + 7) * (x : ℝ) ^ ((999 : ℝ) / 1000) ≤ 1 / (3 * 3888168 * Real.exp 1) * x) :
    3888168 * Real.exp 1 * ((ℓ ^ n) ^ 2 * ℓ ^ 7) * (x : ℝ) ^ ((999 : ℝ) / 1000) ≤
      (x : ℝ) / 3 := by
  have hpow : (ℓ ^ n) ^ 2 * ℓ ^ 7 = ℓ ^ (2 * n + 7) := by ring
  rw [hpow]
  have hk : 0 ≤ 3888168 * Real.exp 1 := by positivity
  calc 3888168 * Real.exp 1 * ℓ ^ (2 * n + 7) * (x : ℝ) ^ ((999 : ℝ) / 1000)
      = (3888168 * Real.exp 1) * (ℓ ^ (2 * n + 7) * (x : ℝ) ^ ((999 : ℝ) / 1000)) := by ring
    _ ≤ (3888168 * Real.exp 1) * (1 / (3 * 3888168 * Real.exp 1) * x) :=
        mul_le_mul_of_nonneg_left hP3 hk
    _ = (x : ℝ) / 3 := by field_simp

/-- **The instance bound**: at `x` satisfying the eventual conditions, the general
theorem's right side at the instance is at most `x/(log x)^n`. -/
theorem switched_rhs_le (x n : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (hx : 7 ≤ x)
    (hℓ1 : 1 ≤ Real.log x) (hℓbig : 4665600 * Real.exp 1 ≤ Real.log x)
    (hlogT : Real.log x / 25 ≤ Real.log ((zN x - 1 : ℕ) : ℝ))
    (hP1 : Real.log x ^ (3 * n + 12) * Real.exp (-(c / 5 * Real.sqrt (Real.log x))) ≤
      1 / (324 * Real.exp 1 * C))
    (hP3 : Real.log x ^ (2 * n + 7) * (x : ℝ) ^ ((999 : ℝ) / 1000) ≤
      1 / (3 * 3888168 * Real.exp 1) * x) :
    Real.exp 1 * (1 + Real.log (switchedQ x)) *
      (Real.log x ^ (n + 5) *
          (2 * Real.log x ^ (n + 5) * C *
              Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) *
              ((4 * x + 2 : ℕ) : ℝ) * (1 + Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3))) +
            4 * Real.log (switchedQ x) * (7 * (x : ℝ) ^ ((2 : ℝ) / 3))) +
        5400 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 3 *
          (2 * ((4 * x + 2 : ℕ) : ℝ) / Real.log x ^ (n + 5) +
            2 * Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)) +
            2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5))) +
        7200 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 2 * (switchedQ x : ℝ) *
          Real.sqrt ((4 * x + 2 : ℕ) : ℝ)) ≤
      (x : ℝ) / Real.log x ^ n := by
  have hx1 : 1 ≤ x := by omega
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hX0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hXθ0 : 0 ≤ (x : ℝ) ^ ((999 : ℝ) / 1000) := Real.rpow_nonneg hX0 _
  have hE0 : 0 ≤ Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))) :=
    (Real.exp_pos _).le
  obtain ⟨hlQ0, hlQ⟩ := log_switchedQ_le (by omega : 2 ≤ x)
  have hlY := log_four_mul_add_two_le (by omega : 5 ≤ x)
  have hlY0 : 0 ≤ Real.log ((4 * x + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * x + 2))
  obtain ⟨hK1, hKθ, hlK⟩ := K₁_facts hx
  have hlK0 : 0 ≤ Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) := Real.log_nonneg hK1
  have hY : ((4 * x + 2 : ℕ) : ℝ) ≤ 6 * x := by
    push_cast
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    linarith
  have hu1 : 1 ≤ Real.log x ^ n := one_le_pow₀ hℓ1
  have hu0 : 0 < Real.log x ^ n := by linarith
  have hL : 0 < Real.log x ^ (n + 5) := by positivity
  have hbr := bracket_le (Real.log x ^ (n + 5)) (Real.log x) x ((x : ℝ) ^ ((999 : ℝ) / 1000)) C
    (Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ)))) (Real.log (switchedQ x))
    (Real.log ((4 * x + 2 : ℕ) : ℝ)) (Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)))
    ((4 * x + 2 : ℕ) : ℝ) (7 * (x : ℝ) ^ ((2 : ℝ) / 3))
    (Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)))
    (2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5)))
    ((switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ))
    hL hℓ1 hX0 hC.le hE0 hlQ hlY0 hlY hlK0 hlK (Nat.cast_nonneg _) hY (by linarith) hKθ
    (Real.sqrt_nonneg _) (sqrt_K₁_mul_Y_le hx1) (by positivity) (two_Y_div_sqrt_K₀_le hx1)
    (by positivity) (switchedQ_mul_sqrt_le hx1)
  have hbr0 := bracket_nonneg (Real.log x ^ (n + 5)) C
    (Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ)))) (Real.log (switchedQ x))
    (Real.log ((4 * x + 2 : ℕ) : ℝ)) (Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)))
    ((4 * x + 2 : ℕ) : ℝ) (7 * (x : ℝ) ^ ((2 : ℝ) / 3))
    (Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)))
    (2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5)))
    ((switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ))
    hL hC.le hE0 hlQ0 hlY0 hlK0 (Nat.cast_nonneg _) (by linarith) (Real.sqrt_nonneg _)
    (by positivity) (by positivity)
  have hexp := expanded_le (Real.log x ^ n) (Real.log x) x ((x : ℝ) ^ ((999 : ℝ) / 1000)) C
    (Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ)))) hu1 hℓ1 hXθ0
  rw [← pow_add] at hexp
  have h1 := piece_exp_le x n C c hC hc (Real.log x) hlogT hP1 (by linarith)
  have h2 := piece_main_le x (Real.log x) hℓbig
  have h3 := piece_power_le x n (Real.log x) hP3
  have hF : Real.exp 1 * (1 + Real.log (switchedQ x)) ≤ Real.exp 1 * (3 * Real.log x) :=
    mul_le_mul_of_nonneg_left (by linarith) he0.le
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul hF hbr hbr0 (by positivity)) hu0.le
  rw [le_div_iff₀ hu0]
  have hassoc : 7200 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 2 * (switchedQ x : ℝ) *
      Real.sqrt ((4 * x + 2 : ℕ) : ℝ) = 7200 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 2 *
      ((switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ)) := by ring
  rw [hassoc]
  refine hstep.trans (hexp.trans ?_)
  linarith only [h1, h2, h3]

/-- `x/(log x)^n ⩽ x/(log x)^A` for `A ⩽ n` and `log x ⩾ 1`. -/
theorem div_log_pow_le_div_log_rpow (x n : ℕ) (A : ℝ) (hA : A ≤ n) (hℓ1 : 1 ≤ Real.log x) :
    (x : ℝ) / Real.log x ^ n ≤ (x : ℝ) / Real.log x ^ A := by
  have hpos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
  have hle : Real.log x ^ A ≤ Real.log x ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 hA
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg x) hpos hle

/-- `L = (log x)^{n+5} ⩽ (log T_min)^{n+6}` once `log T_min ⩾ (log x)/25` and
`log x ⩾ 25^{n+6}`. -/
theorem logL_le (x n : ℕ) (hℓ25 : (25 : ℝ) ^ (n + 6) ≤ Real.log x)
    (hlogT : Real.log x / 25 ≤ Real.log ((zN x - 1 : ℕ) : ℝ)) :
    Real.log x ^ (n + 5) ≤ Real.log ((zN x - 1 : ℕ) : ℝ) ^ ((n : ℝ) + 6) := by
  have hℓ0 : 0 ≤ Real.log x := le_trans (by positivity) hℓ25
  rw [show ((n : ℝ) + 6) = ((n + 6 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact (pow_le_div_pow_succ (Real.log x) (n + 5) hℓ25).trans
    (pow_le_pow_left₀ (by positivity) hlogT (n + 6))

end SwitchedBV

open SwitchedDistribution SwitchedBV ConvolutionBV

/-- **WS3: the switched distribution from Siegel–Walfisz** (Brief 76).
`switchedDistribution_obligation` (Brief 75, frozen) holds under
`siegelWalfisz_obligation`.

The route: the switched weights factor exactly as `a_j = α_j ∗ β` on the window
`[2x + 3, 4x + 2]` (`switchedA_eq_conv`), with `|α_j| ⩽ 1` supported in
`[x^{2/5}, 7x^{2/3}]` and `β` the primes `⩾ z`; the remainder sum is a sum of
discrepancies at the moduli `q = 2r ⩽ 2x^{499/1000}` (`switchedRemSum_le`); the general
window theorem `sum_norm_apDiscrepancy_windowConv_le` (Brief 76, WS1, unconditional)
bounds that sum, its small-conductor input coming from Siegel–Walfisz
(`primeCharSum_small_of_siegelWalfisz`, WS2) and its large conductors from the
corrected type-II estimate; the result is `⩽ x/(log x)^A` eventually.

**Conditional** on `siegelWalfisz_obligation` (Koukoulopoulos' Theorem 12.1, in a form
his printed statement implies), not proved here. It is ineffective (Siegel's theorem),
so no threshold here is effective. This is a Bombieri–Vinogradov-type estimate for a
bilinear convolution, of a classical kind; it is not new, and it says nothing about
Sophie Germain primes. -/
theorem switchedDistribution_of_siegelWalfisz (hSW : siegelWalfisz_obligation) :
    switchedDistribution_obligation := by
  intro j A hA
  set n := ⌈A⌉₊ with hn
  obtain ⟨C, c, hC, hc, T₀, hW⟩ :=
    primeCharSum_small_of_siegelWalfisz hSW ((n : ℝ) + 6) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop 7,
    eventually_rpow_ge (θ := (1 : ℝ) / 50) (by norm_num) (max 2 ((T₀ : ℝ) + 1)),
    eventually_log_ge 1, eventually_log_ge ((25 : ℝ) ^ (n + 6)),
    eventually_log_ge (4665600 * Real.exp 1),
    eventually_log_pow_mul_exp_le (3 * n + 12) (a := c / 5) (by positivity)
      (ε := 1 / (324 * Real.exp 1 * C)) (by positivity),
    eventually_log_pow_mul_rpow_le (2 * n + 7) (θ := (999 : ℝ) / 1000) (by norm_num)
      (ε := 1 / (3 * 3888168 * Real.exp 1)) (by positivity)]
    with x hx7 ht hℓ1 hℓ25 hℓbig hP1 hP3
  have hx1 : 1 ≤ x := by omega
  obtain ⟨hz3, hsq, hlogT⟩ := zN_facts x ((le_max_left _ _).trans ht)
  -- `T_min = z − 1` is at least `T₀ + 1` and at least `1`
  have ht1 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 50) := le_trans (by norm_num) ((le_max_left _ _).trans ht)
  have htt : (x : ℝ) ^ ((1 : ℝ) / 50) ≤ ((x : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 := by nlinarith
  have hTr : (T₀ : ℝ) + 1 ≤ ((zN x - 1 : ℕ) : ℝ) :=
    ((le_max_right _ _).trans ht).trans (htt.trans hsq)
  have hT0 : T₀ ≤ zN x - 1 := by
    have : (T₀ : ℝ) < ((zN x - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  have hT1 : 1 ≤ zN x - 1 := by omega
  have hLB := logL_le x n hℓ25 hlogT
  have hsmall := switched_small j x hx1 ((n : ℝ) + 6) C c (by positivity) hc hC T₀ hW hT0 hT1
    (Real.log x ^ (n + 5)) hLB (switchedQ x)
  have hgen := sum_norm_apDiscrepancy_windowConv_le (switchedAlpha j x) (switchedBeta x)
    (2 * x + 3) (4 * x + 2) (switchedQ x) ((x : ℝ) ^ ((2 : ℝ) / 5))
    (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) (Real.log x ^ (n + 5))
    (2 * Real.log x ^ (n + 5) * C * Real.exp (-c * Real.sqrt (Real.log ((zN x - 1 : ℕ) : ℝ))))
    (4 * Real.log (switchedQ x)) (by omega) (by omega) (by omega)
    ((switchedQ_le hx1).trans (by omega)) (one_le_pow₀ hℓ1)
    (by positivity) (by linarith [(log_switchedQ_le (by omega : 2 ≤ x)).1])
    (Real.rpow_pos_of_pos (by exact_mod_cast hx1) _) (K₁_facts hx7).1
    (fun k => norm_switchedAlpha_le j x k hx1) (norm_switchedBeta_le x) (switchedBeta_zero x)
    (fun k hk => switchedAlpha_support hx1 hk) hsmall
  have hrhs := switched_rhs_le x n C c hC hc hx7 hℓ1 hℓbig hlogT hP1 hP3
  calc switchedRemSum j x
      ≤ ∑ q ∈ Icc 1 (switchedQ x), ‖TypeI.apDiscrepancy (switchedConv j x) (4 * x + 2) q 1‖ :=
        switchedRemSum_le j x hx1 hz3
    _ ≤ _ := hgen
    _ ≤ (x : ℝ) / Real.log x ^ n := hrhs
    _ ≤ (x : ℝ) / Real.log x ^ A := div_log_pow_le_div_log_rpow x n A (Nat.le_ceil A) hℓ1

/-- **Chen's argument for `2p + 1` on two named hypotheses** (Brief 76).
Under `linearSieve_obligation` and `siegelWalfisz_obligation` there are infinitely many
primes `p` with `2p + 1` a product of at most two primes: Brief 75's
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve` with its third hypothesis,
`switchedDistribution_obligation`, discharged by `switchedDistribution_of_siegelWalfisz`.

**Conditional** on two classical theorems, the linear sieve (the Jurkat–Richert theorem
in the form registered at Brief 74) and the Siegel–Walfisz theorem, neither proved here;
Siegel–Walfisz is ineffective. The result is known (the analogue of Chen's theorem for
`2p + 1`); this is the textbook argument formalised, not a new result. It is not a
statement about Sophie Germain primes and is not evidence for the Sophie Germain
conjecture; the Brun survivor bound remains the project's only unconditional lower
bound. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz
    (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  ChenDyadic.exists_prime_almostPrime_two_mul_add_one_of_linearSieve hLS hSW
    (switchedDistribution_of_siegelWalfisz hSW)

end PsiQ2
