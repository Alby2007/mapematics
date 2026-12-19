import PsiQ2.GeneralQ.MaximalHypotheses
import PsiQ2.Parametric.HypothesesV4

/-!
# v4 hypotheses from a maximal configuration

The Step 4b and case-(iii) inputs are unchanged from the v3 framework.  The
only additional numerical input is `tau q < c`.
-/

namespace PsiQ2

/-- Maximality of the configuration value, together with the `tau` threshold,
discharges all numerical hypotheses of the v4 framework. -/
theorem configMax_hypotheses_v4 {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    {c : ℚ} (hc : IsConfigMax q c) (htau : tau q < c) :
    Q2HypothesesV4 q c where
  q_prime := hq
  q_ge_five := h5
  c_pos := configMax_pos hq hc
  tau := htau
  case3 := fun r hrprime hqr hexp => (configMax_case3 hq hc r hrprime hqr hexp).le
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      configMax_step4b hq (by omega) hc r a s d ℓ hrprime hqr ha hsodd hsmin
        hq2s hds hdne hℓprime hqℓ hℓquot hℓpred

end PsiQ2
