import PsiQ2.General.HLMArithmetic
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic certificates for Theorem A at `q = 3`

The certificate layer of gt-brief-03: the numeral comparison
`121/521 < 85/301`, the Lemma-2.5 function `g_q` with its value and
antitonicity at the extremal prime, and the ratio-monotonicity certificates
`λ(p) ≤ λ(p^α)` in strict and non-strict form with their inversions.
Everything here is elementary rational arithmetic, guided but machine-checked.
-/

namespace PsiQ2

/-- The numeral certificate `121/521 < 85/301`: [4]'s bound at `q = 5` is
strictly below the `q = 3` extremal ratio, closing every `f(5)` descent on
the mission-critical path. -/
theorem hlmF_five_lt_85_301 : (121 / 521 : ℚ) < 85 / 301 := by norm_num

/-- The Lemma-2.5 function `g_q(p)` of [5] §2: the quantitative semidirect
bound, as a rational function of the two primes. -/
def hlmGQ (q p : ℚ) : ℚ :=
  (p ^ 2 - p + 1 + p * (q ^ 2 - q)) / ((p ^ 2 - p + 1) * (q ^ 2 - q + 1))

/-- `g₃(7) = 85/301` — the extremal ratio is the Lemma-2.5 value at the
smallest admissible prime. -/
theorem gq3_at_seven : hlmGQ 3 7 = 85 / 301 := by
  unfold hlmGQ
  norm_num

/-- The one genuine monotonicity-shaped certificate of the brief: at integer
`p₂ ≥ 7`, `g₃(p₂) ≤ g₃(7)`.  The cross-multiplied difference factors exactly
as `42(7p − 1)(p − 7)`. -/
theorem gq3_antitone {p₂ : ℕ} (hp : 7 ≤ p₂) : hlmGQ 3 (p₂ : ℚ) ≤ hlmGQ 3 7 := by
  rw [gq3_at_seven]
  unfold hlmGQ
  have hp7 : (7 : ℚ) ≤ p₂ := by exact_mod_cast hp
  have hquad : (p₂ : ℚ) ^ 2 - p₂ + 1 + p₂ * (3 ^ 2 - 3) = (p₂ : ℚ) ^ 2 + 5 * p₂ + 1 := by ring
  rw [hquad]
  have hsimpl : ((p₂ : ℚ) ^ 2 - p₂ + 1) * (3 ^ 2 - 3 + 1) = 7 * ((p₂ : ℚ) ^ 2 - p₂ + 1) := by ring
  rw [hsimpl]
  have hdenpos : (0 : ℚ) < 7 * ((p₂ : ℚ) ^ 2 - p₂ + 1) := by
    have h1 : (0 : ℚ) < (p₂ : ℚ) ^ 2 - p₂ + 1 := by nlinarith [sq_nonneg ((p₂ : ℚ) - 1)]
    positivity
  rw [div_le_div_iff₀ hdenpos (by norm_num : (0:ℚ) < 301)]
  have hkey : (0 : ℚ) ≤ 42 * (7 * (p₂ : ℚ) - 1) * ((p₂ : ℚ) - 7) := by
    have h7p1 : (0 : ℚ) ≤ 7 * (p₂ : ℚ) - 1 := by linarith
    have hp7m : (0 : ℚ) ≤ (p₂ : ℚ) - 7 := by linarith
    positivity
  nlinarith [hkey]

/-- The normalized cyclic ratio `λ(k) = ψ(C_k)/k`. -/
noncomputable def hlmLambda (k : ℕ) : ℚ := (psiC k : ℚ) / k

/-- The cross-multiplied core of the ratio monotonicity: at prime `p` and
`α ≥ 1`, `p^α(p³+1) ≤ p(p^{2α+1}+1)`, the difference factoring exactly as
`p(p^{α−1}−1)(p^{α+2}−1)`; strict for `α ≥ 2`. -/
theorem hlm_lambda_core {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 1 ≤ α) :
    (p : ℚ) ^ α * ((p : ℚ) ^ 3 + 1) ≤ p * ((p : ℚ) ^ (2 * α + 1) + 1) := by
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hexp : 2 * α + 1 = (α - 1) + (α + 2) := by omega
  have hpow1 : (p : ℚ) ^ (2 * α + 1) = (p : ℚ) ^ (α - 1) * (p : ℚ) ^ (α + 2) := by
    rw [hexp, pow_add]
  have hpα : (p : ℚ) ^ α = (p : ℚ) ^ (α - 1) * p := by
    have h1 : α = (α - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_succ]
  have hpY : (p : ℚ) ^ (α + 2) = (p : ℚ) ^ (α - 1) * p ^ 3 := by
    have h2 : α + 2 = (α - 1) + 3 := by omega
    conv_lhs => rw [h2]
    rw [pow_add]
  have hfact : p * ((p : ℚ) ^ (2 * α + 1) + 1) - (p : ℚ) ^ α * ((p : ℚ) ^ 3 + 1) =
      p * ((p : ℚ) ^ (α - 1) - 1) * ((p : ℚ) ^ (α + 2) - 1) := by
    rw [hpow1, hpα, hpY]
    ring
  have hfac1 : (1 : ℚ) ≤ (p : ℚ) ^ (α - 1) := by
    apply one_le_pow₀
    exact_mod_cast hp.one_lt.le
  have hfac2 : (1 : ℚ) ≤ (p : ℚ) ^ (α + 2) := by
    apply one_le_pow₀
    exact_mod_cast hp.one_lt.le
  have hnonneg : (0 : ℚ) ≤ p * ((p : ℚ) ^ (α - 1) - 1) * ((p : ℚ) ^ (α + 2) - 1) := by
    have h1 : (0 : ℚ) ≤ (p : ℚ) ^ (α - 1) - 1 := by linarith
    have h2 : (0 : ℚ) ≤ (p : ℚ) ^ (α + 2) - 1 := by linarith
    positivity
  linarith [hfact, hnonneg]

/-- The strict form of the cross-multiplied core at `α ≥ 2`. -/
theorem hlm_lambda_core_strict {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 2 ≤ α) :
    (p : ℚ) ^ α * ((p : ℚ) ^ 3 + 1) < p * ((p : ℚ) ^ (2 * α + 1) + 1) := by
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hexp : 2 * α + 1 = (α - 1) + (α + 2) := by omega
  have hpow1 : (p : ℚ) ^ (2 * α + 1) = (p : ℚ) ^ (α - 1) * (p : ℚ) ^ (α + 2) := by
    rw [hexp, pow_add]
  have hpα : (p : ℚ) ^ α = (p : ℚ) ^ (α - 1) * p := by
    have h1 : α = (α - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_succ]
  have hpY : (p : ℚ) ^ (α + 2) = (p : ℚ) ^ (α - 1) * p ^ 3 := by
    have h2 : α + 2 = (α - 1) + 3 := by omega
    conv_lhs => rw [h2]
    rw [pow_add]
  have hfact : p * ((p : ℚ) ^ (2 * α + 1) + 1) - (p : ℚ) ^ α * ((p : ℚ) ^ 3 + 1) =
      p * ((p : ℚ) ^ (α - 1) - 1) * ((p : ℚ) ^ (α + 2) - 1) := by
    rw [hpow1, hpα, hpY]
    ring
  have h1p : (1 : ℚ) ≤ p := by linarith
  have hfac1 : (1 : ℚ) < (p : ℚ) ^ (α - 1) := by
    have hge : (p : ℚ) ≤ (p : ℚ) ^ (α - 1) :=
      le_self_pow₀ h1p (by omega)
    linarith
  have hfac2 : (1 : ℚ) < (p : ℚ) ^ (α + 2) := by
    have hge : (p : ℚ) ≤ (p : ℚ) ^ (α + 2) :=
      le_self_pow₀ h1p (by omega)
    linarith
  have hpos : (0 : ℚ) < p * ((p : ℚ) ^ (α - 1) - 1) * ((p : ℚ) ^ (α + 2) - 1) := by
    have h1 : (0 : ℚ) < (p : ℚ) ^ (α - 1) - 1 := by linarith
    have h2 : (0 : ℚ) < (p : ℚ) ^ (α + 2) - 1 := by linarith
    positivity
  linarith [hfact, hpos]

/-- The rational closed form of `psiC` at a prime, in the shape the
ratio-monotonicity assembly consumes. -/
theorem hlm_psiC_prime_rat {p : ℕ} (hp : p.Prime) :
    (psiC p : ℚ) = ((p : ℚ) ^ 3 + 1) / (p + 1) := by
  have h := psiC_prime_pow hp 1
  rw [pow_one] at h
  have hcast : (((p + 1) * psiC p : ℕ) : ℚ) = ((p ^ (2 * 1 + 1) + 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hcast
  have hp1 : (p : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) < p := by exact_mod_cast hp.pos
    positivity
  have hfin : ((p : ℚ) + 1) * (psiC p : ℚ) = (p : ℚ) ^ 3 + 1 := by
    have : (p : ℚ) ^ (2 * 1 + 1) = (p : ℚ) ^ 3 := by ring
    linarith [hcast]
  exact (eq_div_iff_mul_eq hp1).mpr (by linarith [hfin])

/-- The ratio monotonicity of §3.5 row 11, non-strict form: for prime `p` and
`α ≥ 1`, `λ(p) ≤ λ(p^α)`. -/
theorem hlm_lambda_le_prime_pow {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 1 ≤ α) :
    hlmLambda p ≤ hlmLambda (p ^ α) := by
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hpaposQ : (0 : ℚ) < (p ^ α : ℕ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hp1pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hp1inv : (0 : ℚ) < ((p : ℚ) + 1)⁻¹ := by positivity
  unfold hlmLambda
  rw [div_le_div_iff₀ (by exact_mod_cast hp.pos) (by exact_mod_cast hpaposQ)]
  have hid1 : (psiC p : ℚ) = ((p : ℚ) ^ 3 + 1) / (p + 1) := hlm_psiC_prime_rat hp
  have hid2 : (psiC (p ^ α) : ℚ) = ((p : ℚ) ^ (2 * α + 1) + 1) / (p + 1) := by
    have hfin : ((p : ℚ) + 1) * (psiC (p ^ α) : ℚ) = (p : ℚ) ^ (2 * α + 1) + 1 := by
      exact_mod_cast psiC_prime_pow hp α
    rw [mul_comm] at hfin
    exact (eq_div_iff_mul_eq (ne_of_gt hp1pos)).mpr hfin
  rw [hid1, hid2]
  have hcastpow : ((p ^ α : ℕ) : ℚ) = (p : ℚ) ^ α := by push_cast; ring
  rw [hcastpow]
  have key := mul_le_mul_of_nonneg_right (hlm_lambda_core hp hα) hp1inv.le
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring_nf at key ⊢
  linarith [key]

/-- The strict ratio monotonicity at `α ≥ 2` — the equality-propagation
certificate: `λ(p) < λ(p^α)` whenever the prime power is proper. -/
theorem hlm_lambda_lt_prime_pow {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 2 ≤ α) :
    hlmLambda p < hlmLambda (p ^ α) := by
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hpaposQ : (0 : ℚ) < (p ^ α : ℕ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hp1pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hp1inv : (0 : ℚ) < ((p : ℚ) + 1)⁻¹ := by positivity
  unfold hlmLambda
  rw [div_lt_div_iff₀ (by exact_mod_cast hp.pos) (by exact_mod_cast hpaposQ)]
  have hid1 : (psiC p : ℚ) = ((p : ℚ) ^ 3 + 1) / (p + 1) := hlm_psiC_prime_rat hp
  have hid2 : (psiC (p ^ α) : ℚ) = ((p : ℚ) ^ (2 * α + 1) + 1) / (p + 1) := by
    have hfin : ((p : ℚ) + 1) * (psiC (p ^ α) : ℚ) = (p : ℚ) ^ (2 * α + 1) + 1 := by
      exact_mod_cast psiC_prime_pow hp α
    rw [mul_comm] at hfin
    exact (eq_div_iff_mul_eq (ne_of_gt hp1pos)).mpr hfin
  rw [hid1, hid2]
  have hcastpow : ((p ^ α : ℕ) : ℚ) = (p : ℚ) ^ α := by push_cast; ring
  rw [hcastpow]
  have key := mul_lt_mul_of_pos_right (hlm_lambda_core_strict hp hα) hp1inv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring_nf at key ⊢
  linarith [key]
/-- The inverse-`λ` comparison, non-strict form: `p^α/ψ(C_{p^α}) ≤ p/ψ(C_p)`
at prime `p` and `α ≥ 1` — the inversion of the ratio monotonicity. -/
theorem hlm_inv_lambda_le {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 1 ≤ α) :
    (p : ℚ) ^ α / psiC (p ^ α) ≤ p / psiC p := by
  have hle := hlm_lambda_le_prime_pow hp hα
  have hposp : 0 < hlmLambda p := by
    unfold hlmLambda
    have h1 : (0 : ℚ) < psiC p := by exact_mod_cast psiC_pos hp.pos.ne'
    have h2 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    positivity
  have hinv := one_div_le_one_div_of_le hposp hle
  have heq1 : 1 / hlmLambda (p ^ α) = (p : ℚ) ^ α / psiC (p ^ α) := by
    unfold hlmLambda
    rw [one_div_div]
    push_cast
    ring_nf
  have heq2 : 1 / hlmLambda p = (p : ℚ) / psiC p := by
    unfold hlmLambda
    rw [one_div_div]
  rw [← heq1, ← heq2]
  exact hinv

/-- The strict inverse-`λ` comparison at `α ≥ 2` — the equality-propagation
engine of Lemma 2.5. -/
theorem hlm_inv_lambda_lt {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 2 ≤ α) :
    (p : ℚ) ^ α / psiC (p ^ α) < p / psiC p := by
  have hlt := hlm_lambda_lt_prime_pow hp hα
  have hposp : 0 < hlmLambda p := by
    unfold hlmLambda
    have h1 : (0 : ℚ) < psiC p := by exact_mod_cast psiC_pos hp.pos.ne'
    have h2 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    positivity
  have hinv : 1 / hlmLambda (p ^ α) < 1 / hlmLambda p :=
    one_div_lt_one_div_of_lt hposp hlt
  have heq1 : 1 / hlmLambda (p ^ α) = (p : ℚ) ^ α / psiC (p ^ α) := by
    unfold hlmLambda
    rw [one_div_div]
    push_cast
    ring_nf
  have heq2 : 1 / hlmLambda p = (p : ℚ) / psiC p := by
    unfold hlmLambda
    rw [one_div_div]
  rw [← heq1, ← heq2]
  exact hinv

/-- The `q`-denominator positivity certificate for the Lemma-2.5 algebra. -/
theorem hlm_quad_pos {q : ℕ} (hq3 : 3 ≤ q) : (0 : ℚ) < (q : ℚ) ^ 2 - q + 1 := by
  have hq : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  nlinarith [sq_nonneg ((q : ℚ) - 1)]

/-- `psiC p = p² − p + 1` at prime `p`, rationally. -/
theorem hlm_psiC_prime_form {p : ℕ} (hp : p.Prime) :
    (psiC p : ℚ) = (p : ℚ) ^ 2 - p + 1 := by
  rw [hlm_psiC_prime_rat hp]
  have hp1 : (p : ℚ) + 1 ≠ 0 := by
    have h1 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    positivity
  field_simp
  ring

/-- The terminal algebra of Lemma 2.5: `u + (1/v)(1−u) = g_q(p)`. -/
theorem hlm_lemma25_terminal_algebra {p q : ℕ} (hp : p.Prime) (hq3 : 3 ≤ q) :
    (p : ℚ) / ((p : ℚ) ^ 2 - p + 1) +
      (1 / ((q : ℚ) ^ 2 - q + 1)) * (1 - (p : ℚ) / ((p : ℚ) ^ 2 - p + 1)) =
        hlmGQ q p := by
  unfold hlmGQ
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpd : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by
    nlinarith [sq_nonneg ((p : ℚ) - 1)]
  have hqd : (0 : ℚ) < (q : ℚ) ^ 2 - q + 1 := hlm_quad_pos hq3
  have hpdne : (p : ℚ) ^ 2 - p + 1 ≠ 0 := ne_of_gt hpd
  have hqdne : (q : ℚ) ^ 2 - q + 1 ≠ 0 := ne_of_gt hqd
  have h1d : ((p : ℚ) ^ 2 - p + 1 - p) / ((p : ℚ) ^ 2 - p + 1) =
      1 - (p : ℚ) / ((p : ℚ) ^ 2 - p + 1) := by
    rw [sub_div, div_self hpdne]
  rw [← h1d]
  have hmul : (1 / ((q : ℚ) ^ 2 - q + 1)) *
        (((p : ℚ) ^ 2 - p + 1 - p) / ((p : ℚ) ^ 2 - p + 1)) =
      ((p : ℚ) ^ 2 - p + 1 - p) / (((q : ℚ) ^ 2 - q + 1) * ((p : ℚ) ^ 2 - p + 1)) := by
    rw [div_mul_div_comm, one_mul]
  rw [hmul]
  rw [div_add_div _ _ hpdne (mul_ne_zero hqdne hpdne)]
  rw [div_eq_div_iff (mul_ne_zero hpdne (mul_ne_zero hqdne hpdne))
    (mul_ne_zero hpdne hqdne)]
  ring


end PsiQ2
