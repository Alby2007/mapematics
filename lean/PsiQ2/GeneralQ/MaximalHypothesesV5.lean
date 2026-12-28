import PsiQ2.GeneralQ.MaximalHypotheses
import PsiQ2.Parametric.HypothesesV5

/-!
# v5 hypotheses from a maximal configuration

The Step 4b and case-(iii) inputs are unchanged from the v3 framework.  The
input `z₀(q) < c` holds at every maximal configuration value, so no numerical
hypothesis on `c` remains.
-/

namespace PsiQ2

/-- **M5, first half.**  A maximal configuration value exceeds `z₀(q)`. -/
theorem z0_lt_of_isConfigMax {q : ℕ} (hq : q.Prime) {c : ℚ}
    (hc : IsConfigMax q c) : z0 q < c := by
  set p : ℕ := leastPrimeModEqOne q hq.ne_zero with hpdef
  have hp : p.Prime := leastPrimeModEqOne_prime hq.ne_zero
  have hle : qConfigValue q p ≤ c :=
    hc.2 _ (Or.inl ⟨p, hp, leastPrimeModEqOne_dvd_pred hq.ne_zero, rfl⟩)
  refine lt_of_lt_of_le ?_ hle
  have hu : 0 < u p 1 := sg_u_prime_one_pos hp
  have hz : z0 q < 1 := sg_zmax_lt_one hq
  have h : qConfigValue q p = z0 q + u p 1 * (1 - z0 q) := by
    rw [qConfigValue, z0]
    ring
  rw [h]
  exact lt_add_of_pos_right _ (mul_pos hu (sub_pos.mpr hz))

/-- Maximality of the configuration value discharges every numerical
hypothesis of the v5 framework. -/
theorem configMax_hypotheses_v5 {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    {c : ℚ} (hc : IsConfigMax q c) : Q2HypothesesV5 q c where
  q_prime := hq
  q_ge_three := h3
  c_pos := configMax_pos hq hc
  z0_lt := z0_lt_of_isConfigMax hq hc
  case3 := fun r hrprime hqr hexp => (configMax_case3 hq hc r hrprime hqr hexp).le
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      configMax_step4b hq (by omega) hc r a s d ℓ hrprime hqr ha hsodd hsmin
        hq2s hds hdne hℓprime hqℓ hℓquot hℓpred

end PsiQ2
