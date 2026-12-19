import PsiQ2.General.CyclicArithmetic
import Mathlib.GroupTheory.Nilpotent

/-!
# Numerical hypotheses for the parametric residual bound

`Q2Hypotheses q c` is the complete numerical input needed by the parametric
assembly.  Every field is a statement about natural numbers and rationals; no
field mentions a group.  The group-theoretic inputs used by the proof (AAI,
HLM Lemma 2.4, and HLM Theorem 3.1) are proved in the `General` modules and
are not part of this bundle.

* `q_prime`, `q_odd`, and `c_pos` are well-formedness inputs.  Primality of
  `q` is used when comparing prime divisors in the Sylow complement argument;
  oddness is used when strict inequality `q < r` is upgraded to `5 ≤ r`;
  positivity of `c` is used when scaling the cyclic lower bound in Step 1.
* `step1` is consumed by the averaging argument (`small_index_param`): it is
  exactly the comparison needed to turn the lower bound for `psiC` into an
  element of cyclic index `< 2r`.
* `case3` is consumed in case (iii) of the prime-index trichotomy, after the
  exact Sylow ratio calculation gives `psiRatio P ≤ hlmF r`.
* `step4b` is consumed in the noncentralising cyclic-Sylow branch.  There
  `s = |F|`, `d = |Z_F(P)|`, `r^a = |P|`, and a prime `ℓ` dividing both
  `[F : Z_F(P)]` (equivalently `s/d`) and `r - 1`; these are precisely the
  configurations produced by the group-theoretic argument.
-/
namespace PsiQ2

structure Q2Hypotheses (q : ℕ) (c : ℚ) : Prop where
  q_prime : q.Prime
  q_odd : q ≠ 2
  c_pos : 0 < c
  step1 : ∀ r : ℕ, r.Prime → q < r →
    ((r : ℚ) + 1) < 2 * q * (r : ℚ) * c
  case3 : ∀ r : ℕ, r.Prime → q < r →
    hlmF (r : ℚ) ≤ c
  step4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c



/-- The sharper numerical input actually needed by the parametric assembly.
Unlike `Q2Hypotheses.case3`, the exceptional-case estimate is required only
when the arithmetic configuration produced by case (iii) is present: a prime
`ℓ ≥ q` dividing `r - 1`.  Every field remains purely numerical. -/
structure Q2HypothesesV2 (q : ℕ) (c : ℚ) : Prop where
  q_prime : q.Prime
  q_odd : q ≠ 2
  c_pos : 0 < c
  step1 : ∀ r : ℕ, r.Prime → q < r →
    ((r : ℚ) + 1) < 2 * q * (r : ℚ) * c
  case3 : ∀ r : ℕ, r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) →
    hlmF (r : ℚ) ≤ c
  step4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c


/-- The numerical input for the index-`4r` parametric assembly.  The weaker
Step 1′ estimate can produce the additional non-normal Sylow configuration;
the `nonnormal` field is exactly the uniform arithmetic bound excluding that
configuration.  The remaining exceptional and Step 4b inputs are the same as
in the v2 bundle. -/
structure Q2HypothesesV3 (q : ℕ) (c : ℚ) : Prop where
  q_prime : q.Prime
  q_ge_five : 5 ≤ q
  c_pos : 0 < c
  step1 : ∀ r : ℕ, r.Prime → q < r →
    ((r : ℚ) + 1) < 4 * q * (r : ℚ) * c
  nonnormal : 1 / ((q : ℚ) ^ 2 + 3 * q + 3) +
    ((q : ℚ) + 1) ^ 2 / (q : ℚ) ^ 4 < c
  case3 : ∀ r : ℕ, r.Prime → q < r →
    (∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) →
    hlmF (r : ℚ) ≤ c
  step4b : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
    s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
    ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ c

/-- The original bundle is stronger than the v2 bundle. -/
theorem Q2Hypotheses.toV2 {q : ℕ} {c : ℚ} (H : Q2Hypotheses q c) :
    Q2HypothesesV2 q c where
  q_prime := H.q_prime
  q_odd := H.q_odd
  c_pos := H.c_pos
  step1 := H.step1
  case3 := fun r hrprime hqr _hℓ => H.case3 r hrprime hqr
  step4b := H.step4b

universe u

/-- The residual bound proposition parametrised by the smallest prime `q` and
the target constant `c`. -/
def ResidualQ2ParamStatement (q : ℕ) (c : ℚ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ¬ 2 ∣ Fintype.card G →
  (Fintype.card G).minFac = q →
  q ^ 2 ∣ Fintype.card G →
  ¬ Group.IsNilpotent G →
  psiRatio G ≤ c

end PsiQ2
