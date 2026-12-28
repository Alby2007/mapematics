import PsiQ2.Parametric.Hypotheses
import PsiQ2.Parametric.SophieGermain
import PsiQ2.General.NonNormalSylowCube
import PsiQ2.General.SylowIndexSharp
import PsiQ2.General.SylowIndexQ

/-!
# Numerical hypotheses for the v5 parametric residual bound

The v5 framework (GT Brief 14) replaces the v4 input `τ(q) < c` by
`z₀(q) < c`, where `z₀(q) = ψ(q)/ψ(q²)`, and allows `q = 3`.  Step 1 uses
`exists_zpowers_index_lt_q_mul_of_z0` and the non-normal Sylow branch uses
`psiRatio_le_tauCube`, with `tauCube q < z₀(q)` proved below.
-/

namespace PsiQ2

/-- The numerical input for the v5 assembly.  The `case3` and `step4b` fields
are the same arithmetic inputs as in the v2/v3/v4 bundles. -/
structure Q2HypothesesV5 (q : ℕ) (c : ℚ) : Prop where
  q_prime : q.Prime
  q_ge_three : 3 ≤ q
  c_pos : 0 < c
  z0_lt : z0 q < c
  case3 : ∀ r : ℕ, r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) →
    hlmF (r : ℚ) ≤ c
  step4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c

/-- Two odd primes differing strictly differ by at least two, for `q ≥ 3`. -/
lemma add_two_le_of_odd_primes_lt_of_three_le {q r : ℕ} (hqprime : q.Prime)
    (hqge3 : 3 ≤ q) (hrprime : r.Prime) (hqr : q < r) : q + 2 ≤ r := by
  obtain ⟨a, ha⟩ := hqprime.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hrprime.odd_of_ne_two (by omega)
  omega

/-- **M5, second half.**  `tauCube q < z₀(q)` for `q ≥ 3`. -/
lemma tauCube_lt_z0 {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : tauCube q < z0 q := by
  obtain ⟨v, hv⟩ : ∃ v, q = v + 3 := ⟨q - 3, by omega⟩
  have hqQ : (q : ℚ) = v + 3 := by exact_mod_cast hv
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hD1 : ((q : ℚ) ^ 2 + 3 * q + 3) ≠ 0 := by positivity
  have hD2pos : (0 : ℚ) < (q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
    have h : (0 : ℚ) < psiC (q ^ 2) := by
      exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
    rwa [psiC_prime_sq_rat hq] at h
  have hdiff : z0 q - tauCube q =
      (4 * (v : ℚ) ^ 7 + 77 * v ^ 6 + 626 * v ^ 5 + 2779 * v ^ 4 + 7248 * v ^ 3 +
          11041 * v ^ 2 + 8999 * v + 2952) /
        (2 * (q : ℚ) ^ 4 * ((q : ℚ) ^ 2 + 3 * q + 3) *
          ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1)) := by
    have hv' : (v : ℚ) = q - 3 := by linarith
    rw [z0, tauCube, psiC_prime_rat hq, psiC_prime_sq_rat hq]
    have hD2 := hD2pos.ne'
    generalize hD : (q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1 = D at hD2 ⊢
    generalize hE : (q : ℚ) ^ 2 + 3 * q + 3 = E at hD1 ⊢
    field_simp
    rw [← hD, ← hE, hv']
    ring
  have hpos : 0 < z0 q - tauCube q := by
    rw [hdiff]
    have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
    refine div_pos (by positivity) (mul_pos (by positivity) hD2pos)
  linarith

end PsiQ2
